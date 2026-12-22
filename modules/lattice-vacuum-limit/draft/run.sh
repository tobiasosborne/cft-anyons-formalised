#!/bin/bash
# run.sh FILE [olean]: elaborate a draft against the olean files of scratch/clock/lv/build
cd /home/tobiasosborne/Projects/cft-anyons-formalised/lean
O=""; [ -n "$2" ] && O="-R ../scratch/clock/lv -o ../scratch/clock/lv/build/$1.olean"
CFTAF_ORCH=1 scripts/lake.sh env bash -c "LEAN_PATH=\$LEAN_PATH:$(realpath ../scratch/clock/lv/build) lean $O ../scratch/clock/lv/$1.lean"
