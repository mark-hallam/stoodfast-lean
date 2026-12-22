#!/usr/bin/env python3
"""Second checker: verify every theorem named in docs/links.json again with nanoda, a Lean type
checker written separately from Lean itself, so that a bug in Lean's own kernel cannot let a wrong
proof through unnoticed.

lean4export writes the theorems, and everything they rest on (including the parts of Mathlib they
use), to a file; nanoda reads that file and checks every declaration in it. Only Lean's standard
three axioms are permitted: any other axiom in the file, `sorryAx` included, is an error.

What this does not show: that a theorem says what its docstring says, or that the exporter and
nanoda are free of bugs of their own.

Needs a finished `lake build`, and git and cargo. The two tools are fetched at the commits pinned
below and built once under .lake/second-checker.

Usage: python3 scripts/second-checker.py [--threads N] [--keep-export]
Exit status 0 if every theorem passes, 1 otherwise.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import time

# lean4export must read the project's own Lean version. It has no v4.36.0 tag yet: this is
# v4.36.0-rc1, built here with the project's toolchain. Change it together with lean-toolchain.
LEAN4EXPORT = ("https://github.com/leanprover/lean4export.git",
               "df81913eee5519d5a88ae5b0fd701b5298cc29ab")
# nanoda_lib 0.4.32
NANODA = ("https://github.com/ammkrn/nanoda_lib.git",
          "0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929")
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
os.chdir(ROOT)
os.environ["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ.get("PATH", "")
WORK = os.path.join(ROOT, ".lake", "second-checker")


def fail(message):
    sys.exit(f"second-checker: FAILED: {message}")


def fetch(name, source):
    """The tool's source at its pinned commit."""
    url, commit = source
    folder = os.path.join(WORK, name)
    if not os.path.isdir(os.path.join(folder, ".git")):
        subprocess.run(["git", "init", "-q", folder], check=True)
    head = subprocess.run(["git", "-C", folder, "rev-parse", "-q", "--verify", "HEAD"],
                          capture_output=True, text=True).stdout.strip()
    if head != commit:
        subprocess.run(["git", "-C", folder, "fetch", "-q", "--depth", "1", url, commit], check=True)
        subprocess.run(["git", "-C", folder, "checkout", "-q", "--detach", commit], check=True)
    return folder


def exported_theorems(path):
    """Names of the theorems in an export file. Names are stored as a tree: each line gives one
    part and the number of the name it extends."""
    names, theorems = {0: ""}, set()
    with open(path, encoding="utf-8") as f:
        for line in f:
            if '"in"' not in line and '"thm"' not in line:
                continue
            item = json.loads(line)
            if "in" in item:
                part = item.get("str") or item.get("num")
                own = part["str"] if "str" in item else str(part["i"])
                before = names[part["pre"]]
                names[item["in"]] = f"{before}.{own}" if before else own
            elif "thm" in item:
                theorems.add(names[item["thm"]["name"]])
    return theorems


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--keep-export", action="store_true", help="keep the export file")
    args = ap.parse_args()

    index = json.load(open("docs/links.json", encoding="utf-8"))
    names = sorted({t for s in index["specs"] for l in s["links"] for t in l["theorems"]})
    if not names:
        fail("no theorems found in docs/links.json")

    os.makedirs(WORK, exist_ok=True)
    toolchain = open("lean-toolchain", encoding="utf-8").read().strip()
    exporter = fetch("lean4export", LEAN4EXPORT)
    subprocess.run(["lake", f"+{toolchain}", "build", "lean4export"], cwd=exporter, check=True)
    checker = fetch("nanoda", NANODA)
    subprocess.run(["cargo", "build", "--release", "--locked", "--quiet"], cwd=checker, check=True)

    export = os.path.join(WORK, "export.ndjson")
    start = time.time()
    with open(export, "wb") as out:
        # Without LEAN_ABORT_ON_PANIC the exporter skips a name it cannot find and still exits 0.
        code = subprocess.run(
            ["lake", "env", os.path.join(exporter, ".lake/build/bin/lean4export"), "Stoodfast", "--", *names],
            stdout=out, env={**os.environ, "LEAN_ABORT_ON_PANIC": "1"}).returncode
    if code != 0:
        fail(f"lean4export exited {code} (is every theorem in docs/links.json in the build?)")
    exported = exported_theorems(export)
    missing = [n for n in names if n not in exported]
    if missing:
        fail(f"{len(missing)} theorem(s) are not in the export: {', '.join(missing[:10])}")
    print(f"second-checker: {len(names)} theorems exported with all they rest on, "
          f"{os.path.getsize(export) / 1e6:.0f} MB, {time.time() - start:.0f} s", flush=True)

    config = os.path.join(WORK, "nanoda.json")
    with open(config, "w", encoding="utf-8") as f:
        json.dump({"export_file_path": export, "use_stdin": False, "num_threads": args.threads,
                   "permitted_axioms": AXIOMS, "unpermitted_axiom_hard_error": True,
                   "nat_extension": True, "string_extension": True, "print_success_message": True,
                   "pp_to_stdout": True}, f)   # prints the axioms used
    start = time.time()
    run = subprocess.run([os.path.join(checker, "target/release/nanoda_bin"), config],
                         stdout=subprocess.PIPE, text=True)
    print(run.stdout.strip(), flush=True)
    if not args.keep_export:
        os.remove(export)
    if run.returncode != 0:
        fail(f"nanoda did not accept the proofs (exit {run.returncode})")
    print(f"second-checker: PASSED: nanoda accepts all {len(names)} theorems, {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
