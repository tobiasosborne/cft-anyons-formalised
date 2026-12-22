#!/usr/bin/env bash
# The only way to commit to main. Serialised by a lock, so several orchestrators can share
# the checkout. A Lean merge holds the lock for about eight minutes, so allow this command ten minutes.
#
#   scripts/land.sh "message" PATH...      commit exactly these paths (plus derived files), push
#
# It checks the tree that will be committed, HEAD plus your paths, in a temporary directory. Unfinished
# files of other strands neither block you nor slip in, and nobody's working files are touched.
# For a Lean branch, merge it first with scripts/merge-lean.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
msg="$1"; shift
[ $# -gt 0 ] || { echo "land.sh: name the paths you own" >&2; exit 2; }
if [ "${CFTAF_LOCKED:-0}" != 1 ]; then
  exec {fd}>".git/land.lock"
  flock -n "$fd" || { echo "land.sh: waiting for the lock, a merge or another landing is running" >&2; flock "$fd"; }
fi
[ "$(git branch --show-current)" = main ] || { echo "land.sh: not on main" >&2; exit 2; }
derived="dag.md tex/macros.tex tex/all.tex"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
export GIT_INDEX_FILE="$tmp/index"
git read-tree HEAD
git add -A -- "$@"
mkdir "$tmp/tree"; git checkout-index -a --prefix="$tmp/tree/"
# The check and the tests only read the built tree, so they run side by side. Both must pass.
( cd "$tmp/tree" && python3 -B scripts/db.py build
  python3 -B -m unittest discover -q -s tests & tests=$!
  ok=0; python3 -B scripts/db.py check || ok=1
  wait "$tests" || ok=1
  exit "$ok" )
git --work-tree="$tmp/tree" add -- $derived
tree=$(git write-tree); old=$(git rev-parse HEAD)
[ "$tree" != "$(git rev-parse 'HEAD^{tree}')" ] || { echo "land.sh: nothing to commit"; exit 0; }
new=$(git commit-tree "$tree" -p "$old" -m "$msg" \
  -m "Co-Authored-By: ${LAND_AUTHOR:-Claude Opus 5.6 <noreply@anthropic.com>}")
unset GIT_INDEX_FILE
git update-ref -m "land: $msg" refs/heads/main "$new" "$old"
git reset -q                      # the index follows HEAD, working files stay as they are
for f in $derived; do cp "$tmp/tree/$f" "$f"; done
if git remote get-url origin >/dev/null 2>&1; then
  git push -q origin main || echo "land.sh: committed, but the push failed. Tell the advisor." >&2
fi
git log --oneline -1
