#!/bin/sh
# Commit only what is part of the verified build: Stoodfast.lean, the Lean files it imports,
# docs, scripts and top-level documents. Lean files not yet imported (work in progress by a
# parallel worker) are left untracked. Usage: scripts/commit-verified.sh "message"
set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
scripts/check-sorry.sh || { echo "build not clean: nothing committed"; exit 1; }
python3 scripts/axiom-audit.py || { echo "axiom audit failed: nothing committed"; exit 1; }
# untrack Lean files that are not imported
for f in $(git ls-files 'Stoodfast/*.lean'); do
  mod=$(echo "$f" | sed 's/\.lean$//; s#/#.#g')
  grep -q "^import $mod\$" Stoodfast.lean || grep -rqs "^import $mod\$" $(sed -n 's/^import \(Stoodfast\..*\)/\1/p' Stoodfast.lean | sed 's#\.#/#g; s#$#.lean#') || git rm -q --cached "$f"
done
git add Stoodfast.lean *.md LICENSE lakefile.toml lake-manifest.json lean-toolchain .gitignore docs scripts .github
for m in $(sed -n 's/^import \(Stoodfast\..*\)/\1/p' Stoodfast.lean); do git add "$(echo $m | sed 's#\.#/#g').lean"; done
git commit -q -m "$1

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>"
git log --oneline | head -1
