#!/usr/bin/env python3
"""Merge all Lean branches that are ready in one group, with one gate. scripts/regmerge.sh calls this.

    train.py ticket BRANCH CHECKED_SHA CHECKER LEAN_BY MODULE...   put the branch in the queue, print the ticket
    train.py run TICKET                                            with the merge lock held (CFTAF_LOCKED=1)
    train.py dry BRANCH:SHA:MODULE,MODULE ...                      a rehearsal: everything but the change of main

A branch gets its ticket when it is built. Whoever gets the merge lock takes all tickets that are ready, merges the
branches one after the other in a worktree of its own (merge-train), marks the modules, runs lean/scripts/check.sh and
the tests once on the result, and moves main there. The tree that was checked is the tree of main, as for a single
merge. A branch that does not merge cleanly stays out. If the check fails, nothing is merged and every branch goes
alone, as before.

The landing lock is taken only at the end, for the moment in which main moves, so landings of texts do not wait for a
gate. If texts landed meanwhile, they are merged and the database is checked again. If Lean files landed, the group
starts again on the new main. To undo a group: git revert -m 1 of a single "Merge ..." commit of it. Exit of `run`: 0 merged, 2 go alone, 3 the check failed
and the branch was alone in it."""
import datetime
import fcntl
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
QUEUE = ROOT / ".git" / "merge-queue"
TRAIN = Path.home() / ".t3" / "worktrees" / ROOT.name / "merge-train"
DERIVED = ["dag.md", "tex/macros.tex", "tex/all.tex"]
AUTHOR = os.environ.get("LAND_AUTHOR", "Claude Opus 5.6 <noreply@anthropic.com>")
LIMIT = 8


class Stop(Exception):
    pass


def sh(*args, cwd=ROOT, check=True):
    r = subprocess.run([str(a) for a in args], cwd=cwd, capture_output=True, text=True)
    if check and r.returncode:
        raise Stop(f"{' '.join(map(str, args))[:200]}: {(r.stderr or r.stdout).strip()[-600:]}")
    return r.stdout if check else r


def git(*args, cwd=ROOT):
    return sh("git", *args, cwd=cwd).strip()


def worktree(branch):
    path = None
    for line in git("worktree", "list", "--porcelain").splitlines():
        if line.startswith("worktree "):
            path = Path(line[9:])
        if line == f"branch refs/heads/{branch}":
            return path
    return None


def make_ticket(branch, sha, checker, by, modules, pid):
    QUEUE.mkdir(exist_ok=True)
    t = QUEUE / f"{time.time_ns()}-{pid}"
    tmp = QUEUE / f".{t.name}"
    tmp.mkdir()
    for k, v in dict(branch=branch, sha=sha, checker=checker, by=by, modules=" ".join(modules), pid=str(pid),
                     head=git("rev-parse", branch)).items():
        (tmp / k).write_text(v)
    tmp.rename(t)
    return t


def read(t):
    return {f.name: f.read_text() for f in t.iterdir() if f.is_file()} | {"path": t}


def alive(pid):
    try:
        os.kill(int(pid), 0)
        return True
    except OSError:
        return False


def commit(msg, *paths):
    git("add", "--", *paths, cwd=TRAIN)
    if sh("git", "diff", "--cached", "--quiet", cwd=TRAIN, check=False).returncode:
        git("commit", "-q", "-m", msg, "-m", f"Co-Authored-By: {AUTHOR}", cwd=TRAIN)


def merge_imports(base, ours, theirs):
    """The import list of the library: that of `theirs` with the changes of `ours`."""
    def show(ref):
        return git("show", f"{ref}:lean/CftAnyons.lean", cwd=TRAIN).splitlines()
    b, o, new = show(base), show(ours), show(theirs)
    # An import may be removed only together with its file.
    gone = [x for x in b if x not in o or x not in new]
    if any(not x.startswith("import ") or (TRAIN / "lean" / (x.split()[1].replace(".", "/") + ".lean")).exists() for x in gone):
        raise Stop("a line of the import list was removed")
    new = [x for x in new if x not in gone]
    for n in sorted(x for x in o if x.startswith("import ") and x not in b and x not in new):
        group = ".".join(n.split(".")[:2]) + "."
        near = [i for i, x in enumerate(new) if x.startswith(group) and x < n]
        at = max(near or [i for i, x in enumerate(new) if x.startswith("import ") and x < n])
        new.insert(at + 1, n)
    (TRAIN / "lean/CftAnyons.lean").write_text("\n".join(new) + "\n")


def mark(mid, sha, checker):
    p = TRAIN / "modules" / mid / "module.toml"
    t = p.read_text()
    if t.count('status = "accepted"') != 1:
        raise Stop(f"{mid} is not accepted")
    t = t.replace('status = "accepted"', 'status = "verified"')
    line = f'statements_checked = "{checker}, {datetime.date.today().isoformat()}, {sha}"'
    if re.search(r"^statements_checked = .*$", t, flags=re.M):
        t = re.sub(r"^statements_checked = .*$", lambda _: line, t, count=1, flags=re.M)
    else:
        # after the reviewer, or after the status if the review was waived
        after = r"^(reviewer = .*)$" if re.search(r"^reviewer = ", t, flags=re.M) else r'^(status = "verified")$'
        t = re.sub(after, lambda m: m[1] + "\n" + line, t, count=1, flags=re.M)
    if line not in t:
        raise Stop(f"{mid}: no place for statements_checked")
    p.write_text(t)


def add_branch(t, dirty):
    """Merge one branch into the train and mark its modules. On any problem the train is as before."""
    before = git("rev-parse", "HEAD", cwd=TRAIN)
    try:
        touched = set(git("diff", "--name-only", f"main...{t['head']}").splitlines()) - set(DERIVED)
        if touched & dirty:
            raise Stop(f"unlanded edits in the main checkout: {sorted(touched & dirty)[:3]}")
        base = git("merge-base", "HEAD", t["head"], cwd=TRAIN)
        r = sh("git", "merge", "--no-ff", "--no-edit", "-m", f"Merge {t['branch']}", t["head"], cwd=TRAIN, check=False)
        if r.returncode:
            for f in git("diff", "--name-only", "--diff-filter=U", cwd=TRAIN).splitlines():
                if f in DERIVED:
                    git("checkout", "--theirs", "--", f, cwd=TRAIN)
                elif f == "lean/CftAnyons.lean":
                    merge_imports(base, before, t["head"])
                else:
                    raise Stop(f"conflict in {f}")
                git("add", "--", f, cwd=TRAIN)
            git("commit", "-q", "--no-edit", cwd=TRAIN)
        mods = t["modules"].split()
        for m in mods:
            mark(m, t["sha"], t["checker"])
        if mods:
            commit(f"{' '.join(mods)} verified (Lean by {t['by']})", *(f"modules/{m}/module.toml" for m in mods))
        return True
    except Stop as e:
        print(f"train: {t['branch']} stays out: {e}", flush=True)
        sh("git", "merge", "--abort", cwd=TRAIN, check=False)
        git("reset", "-q", "--hard", before, cwd=TRAIN)
        return False


def prepare():
    if not (TRAIN / ".git").exists():
        TRAIN.parent.mkdir(parents=True, exist_ok=True)
        git("worktree", "add", "-q", "--detach", TRAIN, "main")
        r = sh("bash", "scripts/setup-worktree.sh", cwd=TRAIN / "lean", check=False)
        print("train: new worktree", TRAIN, (r.stdout + r.stderr).strip()[-300:], flush=True)
    # The worktree belongs to this script. Nobody works in it.
    sh("git", "merge", "--abort", cwd=TRAIN, check=False)
    git("reset", "-q", "--hard", cwd=TRAIN)
    git("checkout", "-q", "--detach", "main", cwd=TRAIN)


def assemble(tickets):
    """Merge what can be merged. Returns the tickets that are in."""
    prepare()
    dirty = {l[3:].strip('"') for l in git("status", "--porcelain", "-uall").splitlines()}
    # porcelain output was stripped as a whole, so the first line may have lost its leading space
    dirty |= {l.split(maxsplit=1)[-1].strip('"') for l in git("status", "--porcelain", "-uall").splitlines()}
    inside = [t for t in tickets if add_branch(t, dirty)]
    seed = ROOT / "lean" / "scripts" / "seed-build.py"
    for source in [ROOT, *(worktree(t["branch"]) for t in inside)]:
        if source:
            print(sh(sys.executable, "-B", seed, source, cwd=TRAIN, check=False).stdout.strip(), flush=True)
    sh(sys.executable, "-B", "scripts/db.py", "build", cwd=TRAIN)
    commit("Rebuild generated files", *DERIVED)
    return inside


def gate():
    """The full check of the train: Lean, database and tests side by side."""
    jobs = [subprocess.Popen(c, cwd=d) for c, d in (
        (["bash", "scripts/check.sh"], TRAIN / "lean"),
        ([sys.executable, "-B", "scripts/db.py", "check"], TRAIN),
        ([sys.executable, "-B", "-m", "unittest", "discover", "-q", "-s", "tests"], TRAIN))]
    return [j.wait() for j in jobs] == [0, 0, 0]


def clean_at(head):
    return git("rev-parse", "HEAD", cwd=TRAIN) == head and not git("status", "--porcelain", cwd=TRAIN)


def catch_up(main):
    """With the landing lock held: main moved from `main` while the gate ran. False if Lean files moved."""
    now = git("rev-parse", "main")
    if now == main:
        return True
    if any(f.startswith("lean/") for f in git("diff", "--name-only", main, now).splitlines()):
        return False
    r = sh("git", "merge", "--no-ff", "--no-edit", "-m", "Merge the texts that landed meanwhile", now, cwd=TRAIN,
           check=False)
    if r.returncode:
        for f in git("diff", "--name-only", "--diff-filter=U", cwd=TRAIN).splitlines():
            if f not in DERIVED:
                raise Stop(f"conflict with a landing in {f}")
            git("checkout", "--theirs", "--", f, cwd=TRAIN)
            git("add", "--", f, cwd=TRAIN)
        git("commit", "-q", "--no-edit", cwd=TRAIN)
    sh(sys.executable, "-B", "scripts/db.py", "build", cwd=TRAIN)
    commit("Rebuild generated files", *DERIVED)
    sh(sys.executable, "-B", "scripts/db.py", "check", cwd=TRAIN)
    return True


def advance(head):
    if git("branch", "--show-current") != "main":
        raise Stop("the main checkout is not on main")
    git("checkout", "-q", "--", *DERIVED)
    git("merge", "-q", "--ff-only", head)
    # From here on the group is on main. What follows is a service, and its failure must not look like a failed merge.
    if sh("git", "push", "-q", "origin", "main", check=False).returncode:
        print("train: committed, but the push failed. Tell the advisor.", flush=True)
    try:
        copy_build()
    except (OSError, ValueError) as e:
        print("train: build files not copied:", e, flush=True)


def copy_build():
    """The compiled files go to the main checkout. The counter is odd while they are written, see seed-build.py."""
    build, seq = ROOT / "lean/.lake/build", ROOT / "lean/.lake/build.seq"
    n = int(seq.read_text()) // 2 * 2 if seq.exists() else 0
    seq.write_text(f"{n + 1}\n")
    r = sh("rsync", "-a", "--exclude", "*.lock", "--exclude", "*.setup.json", f"{TRAIN}/lean/.lake/build/",
           f"{build}/", check=False)
    if r.returncode:
        raise OSError(r.stderr[-300:])
    seq.write_text(f"{n + 2}\n")


def result(t, text):
    (t["path"] / "result").write_text(text)


def waiting(path):
    """The other tickets without a result. Tickets of processes that are gone are removed."""
    others = []
    for t in sorted(p for p in QUEUE.iterdir() if not p.name.startswith(".") and p != path):
        r = read(t)
        if not alive(r["pid"]):
            shutil.rmtree(t)
        elif "result" not in r:
            others.append(r)
    return others


def run(path, dry=None):
    if dry is None:
        own = read(path)
        if "result" in own:
            print("train:", own["result"])
            shutil.rmtree(path)
            return 0 if own["result"].startswith("merged") else 2
        tickets = [own, *waiting(path)][:LIMIT]
    else:
        tickets = dry
    if not tickets:
        shutil.rmtree(path)
        return 2
    print("train:", ", ".join(t["branch"] for t in tickets), flush=True)
    inside, ok, failed = [], False, False
    try:
        for _ in range(3):
            main = git("rev-parse", "main")
            inside = assemble(tickets)
            head = git("rev-parse", "HEAD", cwd=TRAIN)
            if not inside:
                break
            if not gate() or not clean_at(head):
                failed = True
                break
            if dry is not None:
                ok = True
                break
            with open(ROOT / ".git" / "land.lock", "w") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                if catch_up(main):
                    head = git("rev-parse", "HEAD", cwd=TRAIN)
                    advance(head)
                    ok = True
                    break
            print("train: Lean files landed meanwhile, once more", flush=True)
            tickets = [own, *waiting(path)][:LIMIT]  # with what became ready meanwhile
    except Stop as e:
        print("train:", e, flush=True)
    print(f"train: {'CHECK PASSED' if ok else 'not merged'}", flush=True)
    if dry is not None:
        return 0 if ok else 2
    for t in tickets:
        if ok and t in inside:
            result(t, f"merged in a group of {len(inside)}, {head[:8]}, CHECK PASSED")
        else:
            result(t, "goes alone")
    text = (path / "result").read_text()
    shutil.rmtree(path)
    print("train:", text)
    if failed and len(inside) == 1 and inside[0] is tickets[0]:
        return 3  # it was alone in the check, which would fail again
    return 0 if text.startswith("merged") else 2


def main(argv):
    if argv[1] == "ticket":
        branch, sha, checker, by, *modules = argv[2:]
        print(make_ticket(branch, sha, checker, by, modules, os.environ.get("TRAIN_PID", os.getppid())))
        return 0
    if argv[1] == "run" and os.environ.get("CFTAF_LOCKED") == "1":
        return run(Path(argv[2]))
    if argv[1] == "dry":
        tickets = []
        for a in argv[2:]:
            branch, sha, modules = a.split(":")
            tickets.append(dict(branch=branch, sha=sha, checker="rehearsal", by="rehearsal",
                                modules=modules.replace(",", " "), head=git("rev-parse", branch)))
        return run(None, tickets)
    print(__doc__)
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
