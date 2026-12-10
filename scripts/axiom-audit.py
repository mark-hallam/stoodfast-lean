#!/usr/bin/env python3
"""Axiom audit: run `#print axioms` for every theorem named in docs/links.json and fail if any
depends on anything beyond Lean's standard three (propext, Classical.choice, Quot.sound), in
particular `sorryAx` (an unfinished proof) or any declared `axiom`. Also fails if a named
theorem does not exist in the built library or Lean reports any error.

Needs a finished `lake build` first (it reads the compiled library).

Usage: python3 scripts/axiom-audit.py [--batch-size N]
  --batch-size N   check N theorems per Lean run (default: all in one run; each run reloads
                   the library, so batching only helps if one run is too slow or too large)
Exit status 0 if every theorem passes, 1 otherwise.
"""
import argparse, json, os, re, subprocess, sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
os.chdir(ROOT)
os.environ["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ.get("PATH", "")

ap = argparse.ArgumentParser()
ap.add_argument("--batch-size", type=int, default=0)
args = ap.parse_args()

index = json.load(open("docs/links.json", encoding="utf-8"))
names = sorted({t for s in index["specs"] for l in s["links"] for t in l["theorems"]})
if not names:
    sys.exit("axiom-audit: no theorems found in docs/links.json")

HEADER = ["import Stoodfast", ""]
workdir = os.path.join(".lake", "axiom-audit")
os.makedirs(workdir, exist_ok=True)

size = args.batch_size if args.batch_size > 0 else len(names)
results, failures = {}, []

for b, start in enumerate(range(0, len(names), size)):
    batch = names[start:start + size]
    line_of = {}
    lines = list(HEADER)
    for n in batch:
        lines.append(f"#print axioms {n}")
        line_of[len(lines)] = n  # Lean lines are 1-based
    path = os.path.join(workdir, f"Audit{b}.lean")
    open(path, "w", encoding="utf-8").write("\n".join(lines) + "\n")
    proc = subprocess.run(["lake", "env", "lean", "--json", path],
                          capture_output=True, text=True)
    for raw in proc.stdout.splitlines():
        raw = raw.strip()
        if not raw.startswith("{"):
            continue
        msg = json.loads(raw)
        text = " ".join(msg.get("data", "").split())
        line = msg.get("pos", {}).get("line")
        name = line_of.get(line)
        if msg.get("severity") == "error" or name is None:
            failures.append(f"{name or path + ':' + str(line)}: Lean {msg.get('severity')}: {text}")
            if name:
                results[name] = None
            continue
        if "does not depend on any axioms" in text:
            results[name] = []
            continue
        m = re.search(r"depends on axioms: \[(.*)\]", text)
        if not m:
            failures.append(f"{name}: unrecognised output: {text}")
            results[name] = None
            continue
        results[name] = [a.strip() for a in m.group(1).split(",") if a.strip()]
    if proc.returncode != 0 and not any(results.get(n) is None for n in batch):
        failures.append(f"batch {b}: lean exited {proc.returncode}: {proc.stderr.strip()[:2000]}")

for n in names:
    if n not in results:
        failures.append(f"{n}: no #print axioms output")
    elif results[n]:
        extra = [a for a in results[n] if a not in ALLOWED]
        if extra:
            failures.append(f"{n}: depends on non-standard axioms: {', '.join(extra)}")

ok = len(names) - len({f.split(':')[0] for f in failures if f.split(':')[0] in set(names)})
print(f"axiom-audit: {len(names)} theorems from docs/links.json checked; {ok} pass "
      f"(only {', '.join(sorted(ALLOWED))} or none)")
if failures:
    print(f"axiom-audit: FAILED, {len(failures)} problem(s):")
    for f in failures:
        print("  " + f)
    sys.exit(1)
print("axiom-audit: PASSED")
