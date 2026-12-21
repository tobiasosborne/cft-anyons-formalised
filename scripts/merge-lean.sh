#!/usr/bin/env bash
# Merge one Lean branch into main after the full Lean gate has passed on the merged tree.
#   scripts/merge-lean.sh BRANCH
set -euo pipefail
cd "$(dirname "$0")/.."
if [ "${CFTAF_LOCKED:-0}" != 1 ]; then
  exec {fd}>".git/land.lock"
  flock -n "$fd" || { echo "merge-lean.sh: waiting for the lock" >&2; flock "$fd"; }
fi
[ "$(git branch --show-current)" = main ] || { echo "merge-lean.sh: not on main" >&2; exit 2; }
before=$(git rev-parse HEAD)
# Generated files that somebody's `db.py build` left modified would block the merge.
git checkout -q -- dag.md tex/macros.tex tex/all.tex
if ! git merge --no-ff -q -m "Merge $1" "$1"; then
  echo "merge-lean.sh: the merge did not apply, main is unchanged. Land or set aside your tracked edits to the" >&2
  echo "files it names, run scripts/premerge.sh again, then repeat." >&2
  git merge --abort 2>/dev/null || true; exit 1
fi
if ! (cd lean && scripts/check.sh); then
  echo "merge-lean.sh: gate failed, undoing the merge" >&2
  git reset -q --keep "$before"; exit 1
fi
if git remote get-url origin >/dev/null 2>&1; then git push -q origin main; fi
git log --oneline -1
