#!/usr/bin/env bash
# The only way to run lake or lean here. Every call runs in the systemd slice cftaf-lean.slice,
# which caps total CPU and memory. At most $CFTAF_SLOTS calls run at once, the rest queue.
# CFTAF_ORCH=1 takes a reserved slot, for gates run by an orchestrator.
#
#   scripts/lake.sh build CftAnyons.Foo.Bar
#   scripts/lake.sh env lean scratch/try.lean
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
SLOTS="${CFTAF_SLOTS:-4}"; FIRST=1
DIR="$HOME/.cache/cftaf-lean/slots"; mkdir -p "$DIR"
systemctl --user is-active --quiet cftaf-lean.slice || systemctl --user start cftaf-lean.slice \
  || { echo "lake.sh: run scripts/setup-worktree.sh first" >&2; exit 2; }
if [ "${CFTAF_ORCH:-0}" = 1 ]; then SLOTS=0; FIRST=0; fi
told=0
while true; do
  for i in $(seq "$FIRST" "$SLOTS"); do
    exec {fd}>"$DIR/slot$i"
    if flock -n "$fd"; then
      exec systemd-run --user --scope --quiet --slice=cftaf-lean.slice \
        env LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" lake "$@"
    fi
    exec {fd}>&-
  done
  [ "$told" = 1 ] || echo "lake.sh: all build slots busy, waiting" >&2
  told=1; sleep 3
done
