#!/usr/bin/env python3
"""Merge queue, pushes and worktrees at a glance. Reads only.

  scripts/mergequeue.py                 one report; exit code 1 if something needs attention
  scripts/mergequeue.py --watch MIN     check every three minutes, return at the first new alert or after MIN minutes
"""
import os, re, shutil, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
KEEP = {"t3/add-roadmap-dashboard-sections"}  # not ours, kept on purpose
UNPUSHED, HELD, QUIET, STALE, IDLE = 10, 25, 60, 60, 45  # minutes
DISK_FREE, TREES_GB, TREES = 110, 40, 22


def run(*a, cwd=ROOT):
    return subprocess.run(a, cwd=cwd, capture_output=True, text=True).stdout.strip()


def minutes(t):
    return (time.time() - float(t or 0)) / 60


def ours(pid):
    """Other projects on this machine have a scripts/land.sh too."""
    try:
        return ROOT.name in os.readlink(f"/proc/{pid}/cwd")
    except OSError:
        return False


def report():
    rows, alerts = [], []
    n = int(run("git", "rev-list", "--count", "origin/main..main") or 0)
    if n:
        first = run("git", "log", "--first-parent", "--format=%ct", "origin/main..main").split()[-1]
        if minutes(first) > UNPUSHED:
            alerts.append(f"{n} commits on main not pushed for {minutes(first):.0f} min")
    quiet = minutes(run("git", "log", "-1", "--format=%ct", "main"))
    if quiet > QUIET:
        alerts.append(f"no landing for {quiet:.0f} min")
    jobs = []
    for l in run("ps", "-eo", "pid,etimes,args").splitlines():
        m = re.match(r"\s*(\d+)\s+(\d+)\s+(?:/usr/bin/env )?(?:/bin/)?(?:ba)?sh (?:\S*/)?scripts/(regmerge|merge-lean|land)\.sh(.*)", l)
        if m and ours(m[1]):
            jobs.append(f"{m[3]}{m[4][:60]} ({int(m[2]) // 60} min)")
            if int(m[2]) / 60 > HELD:
                alerts.append(f"{m[3]} runs or waits for {int(m[2]) // 60} min:{m[4][:60]}")
    trees = [b.split("\n") for b in run("git", "worktree", "list", "--porcelain").split("\n\n")]
    count = 0
    for t in trees:
        path = Path(t[0].removeprefix("worktree "))
        branch = next((x.removeprefix("branch refs/heads/") for x in t if x.startswith("branch ")), "detached")
        if path == ROOT:
            continue
        count += 1
        ref = branch if branch != "detached" else run("git", "rev-parse", "HEAD", cwd=path)
        ahead = int(run("git", "rev-list", "--count", f"main..{ref}") or 0)
        behind = int(run("git", "rev-list", "--count", f"{ref}..main") or 0)
        dirty = [l for l in run("git", "--no-optional-locks", "status", "--porcelain", cwd=path).splitlines() if not l.endswith(" .claude/")]
        gitdir = Path(run("git", "rev-parse", "--absolute-git-dir", cwd=path))
        last = max([p.stat().st_mtime for p in (gitdir / "index", gitdir / "HEAD", gitdir / "logs/HEAD") if p.exists()]
                   + [(path / l[3:]).stat().st_mtime for l in dirty if (path / l[3:]).exists()], default=0)
        rows.append(f"{branch:42} ahead {ahead:3} behind {behind:3} changed {len(dirty):3} active {minutes(last):5.0f} min ago")
        if branch in KEEP:
            continue
        if ahead == 0 and not dirty and minutes(last) > IDLE:
            alerts.append(f"merged and idle, remove: {path}")
        elif minutes(last) > STALE:
            alerts.append(f"unmerged work without activity for {minutes(last):.0f} min: {branch}")
    base = Path.home() / ".t3/worktrees" / ROOT.name
    size = int((run("du", "-s", "--block-size=1G", str(base)) or "0").split()[0]) if base.exists() else 0
    free = shutil.disk_usage(ROOT).free / 2**30
    if free < DISK_FREE:
        alerts.append(f"only {free:.0f} GB free")
    if size > TREES_GB or count > TREES:
        alerts.append(f"{count} worktrees, {size} GB")
    head = [f"last landing {quiet:.0f} min ago, unpushed {n}, worktrees {count} ({size} GB), free {free:.0f} GB",
            "jobs: " + ("; ".join(jobs) or "none")]
    return head + rows, alerts


def main():
    if "--watch" not in sys.argv:
        out, alerts = report()
        print("\n".join(out + ["ALERT " + a for a in alerts]))
        return bool(alerts)
    end, key = time.time() + 60 * float(sys.argv[sys.argv.index("--watch") + 1]), lambda a: re.sub(r"\d+", "#", a)
    known = {key(a) for a in report()[1]}  # what the caller has seen already
    while True:
        time.sleep(180)
        out, alerts = report()
        if any(key(a) not in known for a in alerts) or time.time() > end:
            print("\n".join(out + ["ALERT " + a for a in alerts]))
            return 0


if __name__ == "__main__":
    sys.exit(main())
