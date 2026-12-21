#!/usr/bin/env python3
"""Compare the cft-anyons register with our modules. Read-only on the upstream checkout.

    python3 scripts/upstream.py            # reviewed rows without a module, and changed rows
    python3 scripts/upstream.py --row A13  # one register row in full
    python3 scripts/upstream.py --closure L94  # dependencies, including L94

A module lists its register labels in `rows`, its source files in `source_files` and the upstream
commit it was read at in `source_commit`.
"""
import os
import re
import subprocess
import sys
import tomllib
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UP = Path.home() / "Projects" / "cft-anyons"


def git(*a):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    r = subprocess.run(["git", "--no-optional-locks", "-C", str(UP), *a],
                       capture_output=True, text=True, env=env, timeout=20)
    if r.returncode:
        raise RuntimeError(f"upstream git {a[0]}: {r.stderr.strip()}")
    return r.stdout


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


LABEL = re.compile(r"\s*([A-Z]+\d+['′’A-Za-z]?)(?![\w'′’])")


def deps(register, label):
    """Direct dependencies named by leading labels in the register cell."""
    for piece in re.split("[,;]", register[label][3]):
        match = LABEL.match(piece)
        if match and match[1] in register:
            yield match[1]


def closure(register, label):
    """Map the row and its transitive dependencies to their shortest depth."""
    if label not in register:
        raise KeyError(f"no register row {label}")
    depths, pending = {label: 0}, deque([label])
    while pending:
        row = pending.popleft()
        for dep in deps(register, row):
            if dep not in depths:
                depths[dep] = depths[row] + 1
                pending.append(dep)
    return depths


def modules_by_row(modules):
    """Map register labels to the local module ids that name them."""
    covered = {}
    for m in modules:
        for row in dict.fromkeys(m.get("rows", [])):
            covered.setdefault(row, []).append(m["id"])
    return covered


def main(argv):
    head = git("rev-parse", "--short", "HEAD").strip()
    now = rows(git("show", f"{head}:research/README.md"))
    if len(argv) > 2 and argv[1] == "--row":
        print("\n".join(now[argv[2]]))
        return
    modules = {p.parent.name: tomllib.loads(p.read_text())
               for p in sorted((ROOT / "modules").glob("*/module.toml"))}
    covered = modules_by_row(modules.values())
    print(f"upstream HEAD {head}")
    if len(argv) > 2 and argv[1] == "--closure":
        label = argv[2]
        if label not in now:
            sys.exit(f"no register row {label}")
        depths = closure(now, label)
        print("Label\tStatus\tDepth\tModules")
        for row, depth in depths.items():
            print(f"{row}\t{now[row][4]}\t{depth}\t{len(covered.get(row, []))}")
        print(f"{len(depths)} rows, {sum(now[r][4] == 'reviewed' for r in depths)} reviewed, "
              f"{sum(r in covered for r in depths)} with a module")
        return
    for r, mids in covered.items():
        for mid in mids:
            m = modules[mid]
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
