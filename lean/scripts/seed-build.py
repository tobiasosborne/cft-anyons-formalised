#!/usr/bin/env python3
"""Take compiled modules from the main checkout into this worktree, so that nobody compiles again what landed.

    python3 lean/scripts/seed-build.py [CHECKOUT]    (from anywhere in a worktree; scripts/premerge.sh calls it)

With CHECKOUT the files come from that worktree instead of the main checkout; scripts/train.py does that.

A module is taken if its source and the sources of all modules of the project that it imports, directly or not, are
the same in both checkouts and the trace here is another one. This only saves time: Lake compares the hashes in the
traces and compiles whatever does not fit. scripts/merge-lean.sh writes the build of main and makes the counter in
BUILD.seq odd while it does; if the counter is odd or changes meanwhile, what was taken loses its trace, so it is
compiled here. Every problem ends in "nothing taken", never in a failure."""
import hashlib, json, re, shutil, subprocess, sys
from pathlib import Path

IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?(CftAnyons[\w.]*)", re.M)
SEQ = "build.seq"


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout


def closures(lean):
    """Module name -> hash of its source and of everything of the project below it."""
    sources = {}
    for p in [lean / "CftAnyons.lean", *(lean / "CftAnyons").rglob("*.lean")]:
        sources[".".join(p.relative_to(lean).with_suffix("").parts)] = p.read_bytes()
    imports = {m: sorted(set(IMPORT.findall(s.decode())) - {m}) for m, s in sources.items()}
    out, open_ = {}, set()

    def visit(m):
        if m in out:
            return out[m]
        if m not in sources or m in open_:
            return "missing"
        open_.add(m)
        h = hashlib.sha256(sources[m])
        for i in imports[m]:
            h.update(i.encode() + visit(i).encode())
        out[m] = h.hexdigest()
        return out[m]

    sys.setrecursionlimit(10000)
    for m in sources:
        visit(m)
    return out


def dep_hash(trace):
    try:
        return json.loads(trace.read_text()).get("depHash")
    except (OSError, ValueError):
        return None


def files(build, module):
    """The compiled files of a module, the trace last."""
    rel = Path(*module.split("."))
    found = []
    for top in (build / "ir", build / "lib" / "lean"):
        d = top / rel.parent
        if d.is_dir():
            found += [f for f in d.glob(rel.name + ".*") if not f.name.endswith("setup.json")]
    return sorted(found, key=lambda f: (f.name == rel.name + ".trace", str(f)))


def stamp(f):
    try:
        s = f.stat()
        return s.st_mtime_ns, s.st_size, s.st_ino
    except OSError:
        return None


def counter(lean):
    try:
        return int((lean / ".lake" / SEQ).read_text())
    except (OSError, ValueError):
        return 0


def seed(here, main):
    for f in ("lakefile.lean", "lean-toolchain", "lake-manifest.json"):
        if (here / f).read_bytes() != (main / f).read_bytes():
            return f"{f} differs, nothing taken"
    seq = counter(main)
    if seq % 2:
        return "the build of main is being written, nothing taken"
    theirs, ours = closures(main), closures(here)
    b_here, b_main = here / ".lake" / "build", main / ".lake" / "build"
    taken, stamps = [], {}
    for m, h in ours.items():
        trace = Path("lib", "lean", *m.split(".")).with_suffix(".trace")
        new = dep_hash(b_main / trace)
        if h != theirs.get(m) or new is None or new == dep_hash(b_here / trace):
            continue
        (b_here / trace).unlink(missing_ok=True)
        taken.append(b_here / trace)
        for f in files(b_main, m):
            stamps.setdefault(b_here / trace, []).append((f, stamp(f)))
            to = b_here / f.relative_to(b_main)
            to.parent.mkdir(parents=True, exist_ok=True)
            tmp = to.with_name(to.name + ".seed")
            shutil.copy2(f, tmp)
            tmp.replace(to)
    if counter(main) != seq:
        for t in taken:
            t.unlink(missing_ok=True)
        return "the build of main changed meanwhile, nothing taken"
    # Somebody may compile in another worktree, which has no counter.
    moved = [t for t, fs in stamps.items() if any(stamp(f) != old for f, old in fs)]
    for t in moved:
        t.unlink(missing_ok=True)
    return f"{len(taken) - len(moved)} compiled modules taken from {main.parent.name}"


if __name__ == "__main__":
    try:
        here = Path(git("rev-parse", "--show-toplevel").strip()) / "lean"
        main = Path(sys.argv[1] if len(sys.argv) > 1 else
                    git("worktree", "list", "--porcelain").split("\n")[0].removeprefix("worktree ")).resolve() / "lean"
        print("seed-build:", "this is the main checkout" if here == main else seed(here, main))
    except Exception as e:  # a missing file must not stop a merge
        print("seed-build: nothing more taken:", e)
