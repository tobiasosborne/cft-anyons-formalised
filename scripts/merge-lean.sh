#!/usr/bin/env bash
# Merge one Lean branch into main after the full Lean gate has passed on the merged tree.
#   scripts/merge-lean.sh BRANCH
# With CFTAF_GATE_DIR=WORKTREE (scripts/regmerge.sh) the gate runs in the worktree of the branch before the merge. The
# branch contains main, so its tree is the merged tree, and most of it is compiled there already. The trees are
# compared after the merge. Without it, a branch with a worktree goes through scripts/regmerge.sh, and only a branch
# without one is gated here on the merged tree.
set -euo pipefail
cd "$(dirname "$0")/.."
# Called by hand for a branch with a worktree: the same way as regmerge.sh, with no module to mark. So the branch is
# compiled before it takes the lock.
if [ "${CFTAF_LOCKED:-0}" != 1 ] && [ -z "${CFTAF_GATE_DIR:-}" ] && git worktree list | awk -v b="[$1]" '$3==b {f=1} END {exit !f}'; then
  CHECKER=none exec scripts/regmerge.sh "$1" none none
fi
if [ "${CFTAF_LOCKED:-0}" != 1 ]; then
  exec {fd}>".git/land.lock"
  flock -n "$fd" || { echo "merge-lean.sh: waiting for the lock" >&2; flock "$fd"; }
fi
[ "$(git branch --show-current)" = main ] || { echo "merge-lean.sh: not on main" >&2; exit 2; }
before=$(git rev-parse HEAD)
if [ -n "${CFTAF_GATE_DIR:-}" ]; then
  clean() { [ -z "$(git -C "$CFTAF_GATE_DIR" status --porcelain | grep -v '^?? .claude/')" ]; }
  git merge-base --is-ancestor main "$1" || { echo "merge-lean.sh: $1 does not contain main" >&2; exit 1; }
  gated=$(git rev-parse "$1^{tree}")
  [ "$(git -C "$CFTAF_GATE_DIR" rev-parse 'HEAD^{tree}')" = "$gated" ] && clean || { echo "merge-lean.sh: $CFTAF_GATE_DIR is not a clean checkout of $1" >&2; exit 1; }
  (cd "$CFTAF_GATE_DIR/lean" && scripts/check.sh) || { echo "merge-lean.sh: gate failed, nothing merged" >&2; exit 1; }
  # Somebody may have worked there meanwhile.
  [ "$(git rev-parse "$1^{tree}")" = "$gated" ] && clean || { echo "merge-lean.sh: the worktree changed during the gate, nothing merged" >&2; exit 1; }
fi
# Generated files that somebody's `db.py build` left modified would block the merge.
git checkout -q -- dag.md tex/macros.tex tex/all.tex
if ! git merge --no-ff -q -m "Merge $1" "$1"; then
  echo "merge-lean.sh: the merge did not apply, main is unchanged. Land or set aside your tracked edits to the" >&2
  echo "files it names, run scripts/premerge.sh again, then repeat." >&2
  git merge --abort 2>/dev/null || true; exit 1
fi
W="${CFTAF_GATE_DIR:-}"
if [ -n "$W" ]; then
  if [ "$gated" != "$(git rev-parse 'HEAD^{tree}')" ]; then
    echo "merge-lean.sh: the merged tree is not the tree that was checked, undoing the merge" >&2
    git reset -q --keep "$before"; exit 1
  fi
  # Bring the compiled files over, so that short checks in this checkout find them. Lake compares the hashes in the traces.
  # The counter is odd while they are written, see lean/scripts/seed-build.py.
  seq=$(( $(cat lean/.lake/build.seq 2>/dev/null || echo 0) / 2 * 2 )); echo $((seq + 1)) > lean/.lake/build.seq
  if rsync -a --exclude '*.lock' --exclude '*.setup.json' "$W/lean/.lake/build/" lean/.lake/build/; then echo $((seq + 2)) > lean/.lake/build.seq
  else echo "merge-lean.sh: build files not copied" >&2; fi
elif ! (cd lean && scripts/check.sh); then
  echo "merge-lean.sh: gate failed, undoing the merge" >&2
  git reset -q --keep "$before"; exit 1
fi
if git remote get-url origin >/dev/null 2>&1; then git push -q origin main; fi
git log --oneline -1
