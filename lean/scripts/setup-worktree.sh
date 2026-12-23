#!/usr/bin/env bash
# One-time setup of a checkout: link the shared read-only Mathlib, copy the compiled files, install the resource slice.
# The packages directory belongs to almost-idempotent-positive-maps and has the same pinned tag.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)/lean"
SHARED="$HOME/.cache/aipm-lean/packages-v4.36.0"
[ -d "$SHARED/mathlib/.lake/build" ] || { echo "shared Mathlib missing at $SHARED" >&2; exit 1; }
mkdir -p .lake scratch "$HOME/.config/systemd/user"
[ -e .lake/packages ] || ln -s "$SHARED" .lake/packages
# A new worktree starts from the compiled files of the main checkout. Without them the first build takes half an hour.
# Lake compares the hashes in the traces, so what differs is compiled again.
MAIN="$(git worktree list --porcelain | sed -n '1s/^worktree //p')/lean"
if [ "$MAIN" != "$PWD" ] && [ ! -e .lake/build ] && [ -d "$MAIN/.lake/build" ]; then
  rm -rf .lake/build.copy; cp -a "$MAIN/.lake/build" .lake/build.copy
  # Lake writes X.setup.json just before it compiles X and never reads it again. They are 60 % of a build tree.
  find .lake/build.copy/ir -name '*.setup.json' -delete
  mv .lake/build.copy .lake/build
fi
U="$HOME/.config/systemd/user/cftaf-lean.slice"
cmp -s infra/cftaf-lean.slice "$U" || { cp infra/cftaf-lean.slice "$U"; systemctl --user daemon-reload; }
systemctl --user start cftaf-lean.slice
echo "ok: $(pwd)/.lake/packages -> $(readlink .lake/packages)"
