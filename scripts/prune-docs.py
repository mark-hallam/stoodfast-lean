#!/usr/bin/env python3
"""Make the doc-gen4 output small enough to publish.

doc-gen4 documents every module the library imports, which here means all of Mathlib, Lean
and their dependencies: several gigabytes, more than GitHub Pages serves. Those pages are
already published by the Mathlib community, so this script copies the generated site,
drops the pages of every other library, rewrites links to them so they point at the
official Mathlib documentation, and adds a 404 page that forwards any remaining link (for
example from the search box) to the same place.

Usage: python3 scripts/prune-docs.py SOURCE_DIR TARGET_DIR
  SOURCE_DIR  doc-gen4 output (docbuild/.lake/build/doc)
  TARGET_DIR  where to write the site (replaced if it exists)
"""
import os, re, shutil, sys

UPSTREAM = "https://leanprover-community.github.io/mathlib4_docs/"
KEEP_MODULES = {"Stoodfast"}
# Top-level module roots that doc-gen4 documents because they are imported.
DROP_ROOTS = {"Mathlib", "Init", "Lean", "Std", "Lake", "Batteries", "Aesop", "Qq",
              "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Cli",
              "Archive", "Counterexamples"}
HREF = re.compile(r'(href|src)="([^"#:?]+\.html)((?:#[^"]*)?)"')


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    src, dst = sys.argv[1], sys.argv[2]
    if not os.path.isdir(os.path.join(src, "Stoodfast")):
        sys.exit(f"prune-docs: {src} has no Stoodfast/ folder; build the docs first")
    if os.path.exists(dst):
        shutil.rmtree(dst)

    def ignore(directory, names):
        if os.path.normpath(directory) != os.path.normpath(src):
            return []
        dropped = []
        for n in names:
            root = n[:-5] if n.endswith(".html") else n
            if root in DROP_ROOTS:
                dropped.append(n)
        return dropped

    shutil.copytree(src, dst, ignore=ignore)

    rewritten = 0
    for dirpath, _, files in os.walk(dst):
        for f in files:
            if not f.endswith(".html"):
                continue
            path = os.path.join(dirpath, f)
            text = open(path, encoding="utf-8").read()

            def fix(m):
                nonlocal rewritten
                attr, target, frag = m.groups()
                rel = os.path.relpath(os.path.normpath(os.path.join(dirpath, target)), dst)
                first = rel.split(os.sep)[0]
                root = first[:-5] if first.endswith(".html") else first
                if rel.startswith("..") or root not in DROP_ROOTS:
                    return m.group(0)
                rewritten += 1
                return f'{attr}="{UPSTREAM}{rel.replace(os.sep, "/")}{frag}"'

            new = HREF.sub(fix, text)
            if new != text:
                open(path, "w", encoding="utf-8").write(new)

    # Any other link into a dropped library (for example from the search page, which builds
    # its links in JavaScript) lands on 404.html, which forwards it upstream.
    roots = "|".join(sorted(DROP_ROOTS))
    open(os.path.join(dst, "404.html"), "w", encoding="utf-8").write(f"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><title>Not found</title>
<script>
  var m = window.location.pathname.match(/\\/((?:{roots})(?:\\/.*|\\.html))$/);
  if (m) window.location.replace("{UPSTREAM}" + m[1] + window.location.hash);
</script></head>
<body><p>Page not found. Declarations from Mathlib and Lean are documented at
<a href="{UPSTREAM}">the Mathlib documentation</a>.</p></body></html>
""")
    size = sum(os.path.getsize(os.path.join(d, f)) for d, _, fs in os.walk(dst) for f in fs)
    print(f"prune-docs: wrote {dst} ({size / 1e6:.1f} MB), {rewritten} links pointed upstream")


if __name__ == "__main__":
    main()
