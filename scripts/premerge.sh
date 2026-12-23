#!/usr/bin/env bash
# usage: scripts/premerge.sh BRANCH      (run in the main checkout, before scripts/regmerge.sh)
# Bring a Lean branch up to main in its worktree. Resolves the two routine conflicts: the root import
# list (union of both sides) and the generated files (rebuilt). Anything else stops.
# PREMERGE_REF=origin/main takes the last pushed state, which has passed the gate, instead of main.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
branch="$1"; ref="${PREMERGE_REF:-main}"
W=$(git -C "$ROOT" worktree list | awk -v b="[$branch]" '$3==b {print $1}')
[ -n "$W" ] || { echo "no worktree for $branch"; exit 1; }
cd "$W"
[ -z "$(git status --porcelain | grep -v "^?? .claude/")" ] || { echo "worktree dirty:"; git status --short; exit 1; }
base=$(git merge-base HEAD "$ref")
if ! git merge --no-edit "$ref" >/dev/null 2>&1; then
  for f in $(git diff --name-only --diff-filter=U); do
    case "$f" in
      dag.md|tex/macros.tex|tex/all.tex) git checkout --theirs -- "$f"; git add "$f" ;;
      lean/CftAnyons.lean)
        python3 - "$base" "$ref" <<'PY'
import subprocess, sys
from pathlib import Path
base, ref = sys.argv[1:3]
show = lambda ref: subprocess.run(["git", "show", f"{ref}:lean/CftAnyons.lean"], capture_output=True, text=True, check=True).stdout.splitlines()
b, ours, main = show(base), show("HEAD"), show(ref)
new = [l for l in ours if l.startswith("import ") and l not in b and l not in main]
gone = [l for l in b if l not in ours]
# A branch may remove an import only together with the file.
bad = [l for l in gone if not l.startswith("import ") or Path("lean", *l.split()[1].split(".")).with_suffix(".lean").exists()]
assert not bad, f"branch removed lines: {bad}"
main = [l for l in main if l not in gone]
for n in sorted(new):
    group = ".".join(n.split(".")[:2]) + "."
    cands = [i for i, l in enumerate(main) if l.startswith(group) and l < n]
    idx = max(cands) if cands else max(i for i, l in enumerate(main) if l.startswith("import ") and l < n)
    main.insert(idx + 1, n)
Path("lean/CftAnyons.lean").write_text("\n".join(main) + "\n")
print("import list: added", len(new), "lines to main's list")
PY
        git add "$f" ;;
      *) echo "CONFLICT in $f, resolve by hand"; exit 1 ;;
    esac
  done
  git commit -q --no-edit
fi
# Take the compiled files of what landed from the main checkout instead of compiling it again.
python3 -B "$ROOT/lean/scripts/seed-build.py"
python3 -B scripts/db.py build >/dev/null
out=$(python3 -B scripts/db.py check || true); echo "$out" | tail -3
echo "$out" | grep -q ': ok$' || { echo "db check failed on the branch"; exit 1; }
if [ -n "$(git status --porcelain | grep -v "^?? .claude/")" ]; then git add -A dag.md tex/macros.tex tex/all.tex; git commit -q -m "Rebuild generated files after merging main" -m "Co-Authored-By: ${LAND_AUTHOR:-Claude Opus 5.6 <noreply@anthropic.com>}"; fi
git status --short | head -5
git log --oneline -3
