#!/usr/bin/env bash
# The only way to run lake or lean here. Every call runs in the systemd slice cftaf-lean.slice,
# which caps total CPU and memory. Three pools of slots, so that no call waits in the wrong queue:
#   workers        at most $CFTAF_SLOTS calls at once (default 10), the rest queue;
#   CFTAF_ORCH=1   three slots for the short elaborations of orchestrators (statement checks);
#   CFTAF_LOCKED=1 one slot for the holder of the landing lock, set by scripts/regmerge.sh. The lock is
#                  exclusive, so the merge gate never queues, and it builds with more threads and
#                  ten times the CPU weight of a worker, because every landing waits for it.
# Until 2026-12-21 the gate and every check.sh shared one reserved slot with the statement checks, and a
# merge held the landing lock for a quarter of an hour behind the full builds of workers.
#
#   scripts/lake.sh build CftAnyons.Foo.Bar
#   scripts/lake.sh env lean scratch/try.lean
#
# Call it from inside lean/ only, without --dir. elan reads lean-toolchain from the working directory. From
# anywhere else it takes the default toolchain, and that Lake then rebuilds part of the shared packages with
# the wrong Lean while other builds read them (2026-12-20).
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd -P)"
[ "$(pwd -P)" = "$HERE" ] || { echo "lake.sh: run it from $HERE (cd lean first)" >&2; exit 2; }
for a in "$@"; do
  case "$a" in
    --dir|--dir=*|-d|-d?*|+*) echo "lake.sh: no --dir, -d or +toolchain" >&2; exit 2 ;;
    -*) ;;
    *) break ;;
  esac
done
export PATH="$HOME/.elan/bin:$PATH"
SLOTS="${CFTAF_SLOTS:-10}"; POOL=slot; THREADS=2; WEIGHT=100
if [ "${CFTAF_LOCKED:-0}" = 1 ]; then POOL=gate; SLOTS=1; THREADS=8; WEIGHT=1000
elif [ "${CFTAF_ORCH:-0}" = 1 ]; then POOL=orch; SLOTS=3; fi
DIR="$HOME/.cache/cftaf-lean/slots"; mkdir -p "$DIR"
systemctl --user is-active --quiet cftaf-lean.slice || systemctl --user start cftaf-lean.slice \
  || { echo "lake.sh: run scripts/setup-worktree.sh first" >&2; exit 2; }
told=0
while true; do
  for i in $(seq 1 "$SLOTS"); do
    exec {fd}>"$DIR/$POOL$i"
    if flock -n "$fd"; then
      exec systemd-run --user --scope --quiet --slice=cftaf-lean.slice -p CPUWeight="$WEIGHT" \
        env LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-$THREADS}" lake "$@"
    fi
    exec {fd}>&-
  done
  [ "$told" = 1 ] || echo "lake.sh: all slots of the pool $POOL busy, waiting" >&2
  told=1; sleep 3
done
