#!/usr/bin/env bash
# The only way to commit to main. Serialised by a lock, so several orchestrators can share
# the checkout.
#
#   scripts/land.sh "message" PATH...      commit exactly these paths (plus derived files), push
#
# It rebuilds the derived files, runs the checks, and refuses to commit if they fail.
# For a Lean branch, merge it first with scripts/merge-lean.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
msg="$1"; shift
[ $# -gt 0 ] || { echo "land.sh: name the paths you own" >&2; exit 2; }
exec {fd}>".git/land.lock"; flock "$fd"
[ "$(git branch --show-current)" = main ] || { echo "land.sh: not on main" >&2; exit 2; }
python3 -B scripts/db.py build
python3 -B scripts/db.py check
python3 -B -m unittest discover -q -s tests
git add -- "$@" dag.md tex/macros.tex tex/all.tex
git commit -q -m "$msg" -m "Co-Authored-By: ${LAND_AUTHOR:-Claude Opus 5.5 <noreply@anthropic.com>}" \
  -- "$@" dag.md tex/macros.tex tex/all.tex
if git remote get-url origin >/dev/null 2>&1; then git pull -q --rebase --autostash && git push -q; fi
git log --oneline -1
