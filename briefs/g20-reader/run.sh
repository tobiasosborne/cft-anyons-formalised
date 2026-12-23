#!/usr/bin/env bash
# compile the named files of this folder, one Lean process at a time, as imports of each other
D="$(cd "$(dirname "$0")" && pwd -P)"; cd "$D/../../lean" || exit 1
for f in "$@"; do echo "== $f"; s=$SECONDS
  timeout 90 scripts/lake.sh env bash -c "LEAN_PATH=\$LEAN_PATH:$D/out lean --root=$D -o $D/out/$f.olean $D/$f.lean" 2>&1 | head -40; echo "$((SECONDS-s)) s"; done
