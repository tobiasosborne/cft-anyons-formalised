#!/usr/bin/env bash
# The Lean gate: full build, forbidden constructs, and the axioms of every module output that
# modules/*/module.toml names. Run from any checkout. Exit 1 on any problem.
# The pool of build slots follows the caller: a worker queues with the workers, the holder of the landing
# lock (CFTAF_LOCKED=1) has its own slot. See lake.sh.
set -uo pipefail
cd "$(dirname "$0")/.."
fail=0; tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
echo "== build"
scripts/lake.sh build > "$tmp/build" 2>&1 || { echo "BUILD FAILED"; fail=1; }
grep -E "^(error|warning)|^✖" "$tmp/build"
echo "== forbidden constructs and axioms"
python3 -B scripts/gate.py scan || fail=1
python3 -B scripts/gate.py axioms-file > "$tmp/Ax.lean"
if [ "$fail" = 0 ] && grep -q '#print' "$tmp/Ax.lean"; then
  scripts/lake.sh env lean "$tmp/Ax.lean" > "$tmp/ax" 2>&1 || fail=1
  python3 -B scripts/gate.py axioms-check "$tmp/ax" || { cat "$tmp/ax"; fail=1; }
fi
[ "$fail" = 0 ] && echo "CHECK PASSED" || { echo "CHECK FAILED"; exit 1; }
