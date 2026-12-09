#!/bin/sh
# Re-check that Stoodfast/Bridge/NulliusKernel.lean holds an unchanged copy of the Nullius
# kernel. Usage: scripts/check-kernel-copy.sh path/to/nullius/nullius/NulliusKernel.lean
exec python3 - "$1" "$(dirname "$0")/../Stoodfast/Bridge/NulliusKernel.lean" <<'PY'
import hashlib, sys
orig = open(sys.argv[1], encoding="utf-8").read()
copy = open(sys.argv[2], encoding="utf-8").read()
h = hashlib.sha256(orig.encode()).hexdigest()
body = copy.split("namespace NulliusKernel\n\n", 1)[1].rsplit("\nend NulliusKernel\n", 1)[0]
ok = h in copy and body == orig
print(("kernel copy matches " if ok else "kernel copy DIFFERS ") + h)
sys.exit(0 if ok else 1)
PY
