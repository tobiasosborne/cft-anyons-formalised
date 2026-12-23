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
  # Landings that wait go together: whoever gets the lock commits all of them, one commit each, with one check of
  # the last tree. If that fails, every landing goes alone.
  q=".git/land-queue"; mkdir -p "$q"
  me="$q/$(date +%s%N)-$$"; mkdir "$me.tmp"
  printf '%s' "$msg" > "$me.tmp/msg"; printf '%s\0' "$@" > "$me.tmp/paths"; echo $$ > "$me.tmp/pid"
  printf '%s' "${LAND_AUTHOR:-Claude Opus 5.6 <noreply@anthropic.com>}" > "$me.tmp/author"
  mv "$me.tmp" "$me"
  exec {fd}>".git/land.lock"
  flock -n "$fd" || { echo "land.sh: waiting for the lock, a merge or another landing is running" >&2; flock "$fd"; }
else me=""; fi
if [ -n "$me" ] && [ -e "$me/result" ]; then r=$(cat "$me/result"); rm -rf "$me"; [ "$r" = alone ] || { echo "$r"; exit 0; }; me=""; fi
[ "$(git branch --show-current)" = main ] || { echo "land.sh: not on main" >&2; exit 2; }
derived="dag.md tex/macros.tex tex/all.tex"
author="${LAND_AUTHOR:-Claude Opus 5.6 <noreply@anthropic.com>}"
tmp=$(mktemp -d); trap 'rm -rf "$tmp" ${me:+"$me"}' EXIT
export GIT_INDEX_FILE="$tmp/index"
old=$(git rev-parse HEAD)
# Fill the index with HEAD and the paths of the landings, one commit for each that changes something.
stack() {
  new="$old"; done_=(); git read-tree "$old"
  for t in "$@"; do
    if [ "$t" = own ]; then m="$msg"; a="$author"; p=("${paths[@]}")
    else m=$(cat "$t/msg"); a=$(cat "$t/author"); mapfile -d '' -t p < "$t/paths"; fi
    cp "$tmp/index" "$tmp/index.save"
    git add -A -- "${p[@]}" || { cp "$tmp/index.save" "$tmp/index"; [ "$t" != own ] || return 1; echo alone > "$t/result"; continue; }
    tree=$(git write-tree)
    [ "$tree" = "$(git rev-parse "$new^{tree}")" ] || new=$(git commit-tree "$tree" -p "$new" -m "$m" -m "Co-Authored-By: $a")
    [ "$t" = own ] || done_+=("$t")
  done
}
# It checks the tree that will be committed, HEAD plus the paths, in a temporary directory.
verify() {
  rm -rf "$tmp/tree"; mkdir "$tmp/tree"; git checkout-index -a --prefix="$tmp/tree/"
  # The check and the tests only read the built tree, so they run side by side. Both must pass.
  ( cd "$tmp/tree" && python3 -B scripts/db.py build || exit 1
    python3 -B -m unittest discover -q -s tests & tests=$!
    ok=0; python3 -B scripts/db.py check || ok=1
    wait "$tests" || ok=1
    exit "$ok" )
}
paths=("$@"); group=()
if [ -n "$me" ]; then
  for t in .git/land-queue/*; do
    case "$t" in "$me"|*.tmp) continue ;; esac
    [ -e "$t/result" ] && continue
    kill -0 "$(cat "$t/pid")" 2>/dev/null && group+=("$t") || rm -rf "$t"
  done
fi
stack own "${group[@]}"
if ! verify; then
  [ "${#group[@]}" != 0 ] || exit 1
  echo "land.sh: the group of $((${#group[@]} + 1)) landings does not pass, everyone goes alone"
  for t in "${group[@]}"; do echo alone > "$t/result"; done
  group=(); stack own; verify || exit 1
fi
git --work-tree="$tmp/tree" add -- $derived
tree=$(git write-tree)
if [ "$tree" != "$(git rev-parse "$new^{tree}")" ]; then
  # The derived files belong to the last commit of the stack.
  if [ "$new" = "$old" ]; then new=$(git commit-tree "$tree" -p "$old" -m "$msg" -m "Co-Authored-By: $author")
  else new=$(git commit-tree "$tree" -p "$new^" -m "$(git log -1 --format=%B "$new")"); fi
fi
unset GIT_INDEX_FILE
if [ "$new" = "$old" ]; then echo "land.sh: nothing to commit"
else
  git update-ref -m "land: $msg" refs/heads/main "$new" "$old"
  git reset -q                      # the index follows HEAD, working files stay as they are
  for f in $derived; do cp "$tmp/tree/$f" "$f"; done
  if git remote get-url origin >/dev/null 2>&1; then
    git push -q origin main || echo "land.sh: committed, but the push failed. Tell the advisor." >&2
  fi
fi
for t in "${done_[@]}"; do echo "landed in a group: $(git log -1 --format='%h %s' "$new")" > "$t/result"; done
git log --oneline "$old..$new"
