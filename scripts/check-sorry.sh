#!/bin/sh
# Build the library and fail if the build is not clean: a build error, any unfinished proof
# (`sorry` or `admit`, which Lean reports as "declaration uses `sorry`"; older Lean versions
# quote it as 'sorry'), `sorryAx` in any `#print axioms` output, or any linter warning.
# Usage: scripts/check-sorry.sh        (the full build log is kept in .lake/build-check.log)
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
log=.lake/build-check.log
mkdir -p .lake
lake build >"$log" 2>&1
status=$?
if [ "$status" -ne 0 ]; then
  grep -E "error" "$log" | head -40
  echo "check-sorry: lake build failed (exit $status); see $log"
  exit 1
fi
bad=$(grep -nE "^error|declaration uses [\`'\"]sorry[\`'\"]|sorryAx" "$log")
if [ -n "$bad" ]; then
  echo "$bad" | head -40
  echo "check-sorry: build is not clean ($(echo "$bad" | wc -l | tr -d ' ') sorry/error lines); see $log"
  exit 1
fi
# Style and docstring linters (switched on in lakefile.toml): any warning from a library file
# fails the check. Lake's advice to adopt the module system is not a linter warning.
lint=$(grep -nE "^warning: Stoodfast" "$log" | grep -v "designed for use with the module system")
if [ -n "$lint" ]; then
  echo "$lint" | head -40
  echo "check-sorry: $(echo "$lint" | wc -l | tr -d ' ') linter warning(s); see $log"
  exit 1
fi
echo "check-sorry: build clean, no sorry, no linter warnings"
