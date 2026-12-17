#!/usr/bin/env bash
# One-time setup of a checkout: link the shared read-only Mathlib and install the resource slice.
# The packages directory belongs to almost-idempotent-positive-maps and has the same pinned tag.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)/lean"
SHARED="$HOME/.cache/aipm-lean/packages-v4.36.0"
[ -d "$SHARED/mathlib/.lake/build" ] || { echo "shared Mathlib missing at $SHARED" >&2; exit 1; }
mkdir -p .lake scratch "$HOME/.config/systemd/user"
[ -e .lake/packages ] || ln -s "$SHARED" .lake/packages
U="$HOME/.config/systemd/user/cftaf-lean.slice"
cmp -s infra/cftaf-lean.slice "$U" || { cp infra/cftaf-lean.slice "$U"; systemctl --user daemon-reload; }
systemctl --user start cftaf-lean.slice
echo "ok: $(pwd)/.lake/packages -> $(readlink .lake/packages)"
