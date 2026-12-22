#!/usr/bin/env bash
# Elaborates the drafts Hamiltonian.lean, Model.lean, Clauses.lean of this folder in this order, or only
# the ones named. All three are in the library now (Defs/SectorHamiltonian, SectorModel, SectorClauses and others). The compiled files go to scratch/sector-definitions/, nothing enters the library.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
out="$PWD/scratch/sector-definitions"; src="$PWD/modules/sector-definitions"; mkdir -p "$out"
[ $# -gt 0 ] || set -- Hamiltonian Model Clauses
cd lean
for f in "$@"; do
  echo "== $f"
  CFTAF_ORCH=1 scripts/lake.sh env bash -c \
    'LEAN_PATH="$LEAN_PATH:$1" lean --root="$2" -o "$1/$3.olean" "$2/$3.lean"' _ "$out" "$src" "$f"
done
