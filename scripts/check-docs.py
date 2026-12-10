#!/usr/bin/env python3
"""Documentation check: every Lean file in Stoodfast/ has the standard copyright header, a
module docstring (`/-! ... -/`) right after its imports that contains a `## Main results` or
`## Main definitions` section, and every public `theorem`, `lemma`, `def`, `abbrev`,
`structure`, `inductive`, `class` and `opaque` has a docstring (`/-- ... -/`).

Lean's own `linter.missingDocs` (switched on in lakefile.toml) covers definitions but not
theorems; this script covers both. `Stoodfast/Bridge/NulliusKernel.lean` is exempt from the
declaration check because it must stay a byte-for-byte copy of the Nullius kernel.

Usage: python3 scripts/check-docs.py [files...]   (default: every file under Stoodfast/)
Exit status 0 if everything is documented, 1 otherwise.
"""
import glob, os, re, sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
os.chdir(ROOT)

HEADER = ("/-\nCopyright (c) 2026 Stoodfast contributors. All rights reserved.\n"
          "Released under Apache 2.0 license as described in the file LICENSE.\n"
          "Authors: Stoodfast contributors\n-/\n")
EXEMPT_DECLS = {os.path.join("Stoodfast", "Bridge", "NulliusKernel.lean")}
MODIFIERS = r"(?:(?:noncomputable|protected|nonrec|partial|unsafe|scoped|local)\s+)*"
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(private\s+)?" + MODIFIERS +
                  r"(theorem|lemma|def|abbrev|structure|inductive|class|opaque)\s+(\S+)")
INLINE_DOC = re.compile(r"^\s*/--.*-/\s*(?:@\[[^\]]*\]\s*)*" + MODIFIERS +
                        r"(theorem|lemma|def|abbrev|structure|inductive|class|opaque)\b")


def strip_comments_and_strings(lines):
    """Mark lines that are inside a block comment (other than where it ends), so that
    declarations quoted in comments are not checked. Returns a list of booleans."""
    inside, depth = [], 0
    for line in lines:
        inside.append(depth > 0)
        i = 0
        while i < len(line):
            if line.startswith("/-", i):
                depth += 1; i += 2
            elif line.startswith("-/", i) and depth > 0:
                depth -= 1; i += 2
            elif line.startswith("--", i) and depth == 0:
                break
            else:
                i += 1
    return inside


def has_docstring(lines, i):
    """Is declaration line `i` preceded by a `/-- ... -/` docstring (allowing attribute lines
    and blank lines in between)?"""
    if INLINE_DOC.match(lines[i]):
        return True
    j = i - 1
    while j >= 0 and (lines[j].strip() == "" or lines[j].lstrip().startswith("@[")
                      or lines[j].strip() in ("variable", "")):
        j -= 1
    if j < 0 or not lines[j].rstrip().endswith("-/"):
        return False
    while j >= 0 and "/-" not in lines[j].replace("-/", ""):
        j -= 1
    return j >= 0 and "/--" in lines[j]


def check(path):
    problems = []
    text = open(path, encoding="utf-8").read()
    lines = text.split("\n")
    if not text.startswith(HEADER):
        problems.append(f"{path}:1: missing or non-standard copyright header")
    # Module docstring: first command after the header and imports.
    k = HEADER.count("\n") if text.startswith(HEADER) else 0
    while k < len(lines) and (lines[k].startswith("import ") or lines[k].strip() == ""):
        k += 1
    if k >= len(lines) or not lines[k].startswith("/-!"):
        problems.append(f"{path}:{k + 1}: no module docstring (`/-! ... -/`) after the imports")
    else:
        end = k
        while end < len(lines) and "-/" not in lines[end][(3 if end == k else 0):]:
            end += 1
        block = "\n".join(lines[k:end + 1])
        if "## Main results" not in block and "## Main definitions" not in block:
            problems.append(f"{path}:{k + 1}: module docstring has no `## Main results` "
                            "(or `## Main definitions`) section")
    if path in EXEMPT_DECLS:
        return problems
    inside = strip_comments_and_strings(lines)
    for i, line in enumerate(lines):
        if inside[i]:
            continue
        m = DECL.match(line)
        if not m or m.group(1):  # not a declaration, or private
            continue
        if not has_docstring(lines, i):
            problems.append(f"{path}:{i + 1}: {m.group(2)} {m.group(3)} has no docstring")
    return problems


def main():
    files = sys.argv[1:] or sorted(glob.glob("Stoodfast/**/*.lean", recursive=True))
    problems = [p for f in files for p in check(os.path.normpath(f))]
    for p in problems:
        print(p)
    print(f"check-docs: {len(files)} files checked, {len(problems)} problem(s)")
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
