#!/usr/bin/env python3
"""Compare the cft-anyons register with our modules. Read-only on the upstream checkout.

    python3 scripts/upstream.py            # reviewed rows without a module, and changed rows
    python3 scripts/upstream.py --row A13  # one register row in full

A module lists its register labels in `rows`, its source files in `source_files` and the upstream
commit it was read at in `source_commit`.
"""
import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UP = Path.home() / "Projects" / "cft-anyons"


def git(*a):
    return subprocess.run(["git", "-C", str(UP), *a], capture_output=True, text=True, check=True).stdout


def rows(text):
    """Register rows as {label: cells}. Splits on | outside $...$."""
    out = {}
    for line in text.splitlines():
        if not line.startswith("|") or line.startswith(("|---", "| Label")):
            continue
        cells, cur, math = [], "", False
        for ch in line.strip().strip("|"):
            if ch == "$":
                math = not math
            if ch == "|" and not math:
                cells.append(cur.strip())
                cur = ""
            else:
                cur += ch
        cells.append(cur.strip())
        if len(cells) == 6:
            out[cells[0]] = cells
    return out


def main(argv):
    now = rows(git("show", "HEAD:research/README.md"))
    if len(argv) > 2 and argv[1] == "--row":
        print("\n".join(now[argv[2]]))
        return
    head = git("rev-parse", "--short", "HEAD").strip()
    covered = {}
    for p in sorted((ROOT / "modules").glob("*/module.toml")):
        m = tomllib.loads(p.read_text())
        for r in m.get("rows", []):
            covered.setdefault(r, []).append(m)
    print(f"upstream HEAD {head}")
    for r, ms in covered.items():
        for m in ms:
            old = rows(git("show", f"{m['source_commit']}:research/README.md"))
            if r not in now:
                print(f"GONE     {r}  ({m['id']})")
            elif now[r][:5] != old.get(r, [None] * 6)[:5]:
                print(f"CHANGED  {r}  ({m['id']}), now {now[r][4]}")
            diff = git("diff", "--stat", m["source_commit"], "HEAD", "--", *m.get("source_files", []))
            if diff.strip():
                print(f"SOURCE   {m['id']}: {diff.strip().splitlines()[-1].strip()}")
    todo = [r for r, c in now.items() if c[4] == "reviewed" and r not in covered]
    print(f"{len(covered)} rows covered, {len(todo)} reviewed rows without a module:")
    print(" ".join(todo))


if __name__ == "__main__":
    main(sys.argv)
