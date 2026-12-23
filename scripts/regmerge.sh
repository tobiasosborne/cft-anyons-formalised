#!/usr/bin/env bash
# usage: CHECKER="Claude Opus 5.6" scripts/regmerge.sh BRANCH CHECKED_SHA "LEAN BY" MODULE...
# After the statement check (briefs/orchestrator.md): bring the branch up to main (scripts/premerge.sh), mark
# the modules verified on the branch with `statements_checked = "CHECKER, date, CHECKED_SHA"`, merge the branch
# through the Lean gate (scripts/merge-lean.sh, in the worktree) and land the derived files, all under the
# landing lock. Redirect the output to a log and look for "CHECK PASSED". CHECKER is whoever compared the
# statements. Allow twenty minutes: other merges may be ahead of yours.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
: "${CHECKER:?set CHECKER to the model that checked the statements}"
branch="$1"; sha="$2"; by="$3"; shift 3
W=$(git -C "$ROOT" worktree list | awk -v b="[$branch]" '$3==b {print $1}')
[ -n "$W" ] || { echo "no worktree for $branch"; exit 1; }
# Before the lock: bring the branch up to the last pushed main and build it in its worktree, among the workers' builds.
# So a branch that does not build blocks nobody, and under the lock only what landed meanwhile is compiled.
PREMERGE_REF=origin/main "$ROOT/scripts/premerge.sh" "$branch" || { echo "premerge failed, nothing merged"; exit 1; }
mkdir -p "$W/lean/scratch"
(cd "$W/lean" && scripts/lake.sh build > "$W/lean/scratch/prebuild.log" 2>&1) \
  || { echo "the branch does not build, see $W/lean/scratch/prebuild.log"; exit 1; }
# One lock from here to the landing, so main cannot move between the last merge of main into the branch and
# the merge of the branch. Several orchestrators share the checkout.
# With several branches ready, whoever gets the merge lock merges all of them in one group, see scripts/train.py. So
# this branch may be on main already when the lock comes. CFTAF_ALONE=1 keeps a branch out of groups.
exec {mfd}>"$ROOT/.git/merge.lock"
if [ "${CFTAF_ALONE:-0}" != 1 ]; then
  ticket=$(TRAIN_PID=$$ python3 -B "$ROOT/scripts/train.py" ticket "$branch" "$sha" "$CHECKER" "$by" "$@")
  # Until we have the lock, or until another group has taken this branch and written the result.
  flock -n "$mfd" || { echo "regmerge.sh: waiting for the merge lock"; until [ -e "$ticket/result" ] || flock -w 5 "$mfd"; do :; done; }
  rc=0; CFTAF_LOCKED=1 python3 -B "$ROOT/scripts/train.py" run "$ticket" || rc=$?
  [ "$rc" != 0 ] || exit 0
  [ "$rc" != 3 ] || { echo "gate failed, nothing merged"; exit 1; }
  [ "$rc" = 2 ] || echo "train.py failed, $branch goes alone"
  rm -rf "$ticket"
fi
# Alone: the landing lock from here to the landing, so main cannot move between the last merge of main into the
# branch and the merge of the branch.
flock "$mfd"
exec {fd}>"$ROOT/.git/land.lock"
flock -n "$fd" || { echo "regmerge.sh: waiting for the lock"; flock "$fd"; }
export CFTAF_LOCKED=1
"$ROOT/scripts/premerge.sh" "$branch" || { echo "premerge failed, nothing merged"; exit 1; }
cd "$W"
for m in "$@"; do
python3 - "$m" "$sha" "$CHECKER" <<'PY'
import re, sys
from pathlib import Path
import datetime
mid, sha, checker = sys.argv[1:4]
today = datetime.date.today().isoformat()
p = Path(f"modules/{mid}/module.toml"); t = p.read_text()
assert t.count('status = "accepted"') == 1, f"{mid}: not accepted"
t = t.replace('status = "accepted"', 'status = "verified"')
line = f'statements_checked = "{checker}, {today}, {sha}"'
if re.search(r"^statements_checked = .*$", t, flags=re.M):
    t = re.sub(r"^statements_checked = .*$", line, t, count=1, flags=re.M)
else:
    after = r"^(reviewer = .*)$" if re.search(r"^reviewer = ", t, flags=re.M) else r'^(status = "verified")$'
    t = re.sub(after, r"\1\n" + line, t, count=1, flags=re.M)
assert line in t, f"{mid}: could not place statements_checked"
p.write_text(t)
PY
done
python3 -B scripts/db.py build >/dev/null
out=$(python3 -B scripts/db.py check || true); echo "$out" | tail -4
echo "$out" | grep -q ': ok$' || { echo "db check failed on the branch"; git checkout -q -- .; exit 1; }
git checkout -q -- dag.md tex/macros.tex tex/all.tex
[ $# = 0 ] || { git add modules; git commit -q -m "Mark $* verified after the statement check" -m "Co-Authored-By: ${LAND_AUTHOR:-Claude Opus 5.6 <noreply@anthropic.com>}"; }
cd "$ROOT"
CFTAF_GATE_DIR="$W" scripts/merge-lean.sh "$branch"
[ $# = 0 ] && exit 0
paths=""; for m in "$@"; do paths="$paths modules/$m"; done
scripts/land.sh "$* verified (Lean by $by)" $paths 2>&1 | tail -1
