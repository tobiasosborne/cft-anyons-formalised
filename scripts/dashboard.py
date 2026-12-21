#!/usr/bin/env python3
"""Local progress dashboard. Reads the repo, git, the quota caches and T3's thread list; writes nothing.

    python3 scripts/dashboard.py                       # http://127.0.0.1:8377
    python3 scripts/dashboard.py --port 9000 --host 127.0.0.1
    python3 scripts/dashboard.py --json                # print the data once and exit

The page is scripts/dashboard/. `/api/state` is recomputed from disk. Each source fails on its own:
the page then says so and shows no value for it.
Module counts come from the working tree, the history from commits on main.
"""
import argparse
import gzip
import html
import ipaddress
import json
import os
import re
import sqlite3
import subprocess
import sys
import threading
import time
import tomllib
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import unquote, urlsplit

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import db  # noqa: E402
import pace  # noqa: E402
import upstream  # noqa: E402

PORT = 8377
MAX_AGE = 3  # seconds for which several open tabs share one computation
ASSETS = {"/": ("index.html", "text/html"), "/app.js": ("app.js", "text/javascript"),
          "/style.css": ("style.css", "text/css")}
MODULE_FILE = re.compile(r"module\.toml|prose\.tex|lamport\.tex|review-\d{1,2}\.md|review-lean\.md")
MODULE_ID = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
LEAN_MODULE = re.compile(r"CftAnyons(?:\.[A-Za-z0-9_]+)+")
T3_DB = Path.home() / ".t3" / "userdata" / "statev2.sqlite"
TOOL_DIRS = (".claude/",)  # written into every checkout by an agent hook: never work of the project
ACTIVE_RUNS = ("preparing", "starting", "running", "waiting")


# modules --------------------------------------------------------------------
def text(x):
    return x if isinstance(x, str) else ""


def texts(x):
    return [s for s in x if isinstance(s, str)] if isinstance(x, list) else []


def tables(x, name):
    if not isinstance(x, list) or not all(isinstance(e, dict) for e in x):
        raise ValueError(f"`{name}` is not a list of tables")
    return x


def read_module(folder):
    """One module as plain data. An unusable file gives {'id', 'unreadable': reason}."""
    mid = folder.name
    try:
        raw = db.load(folder / "module.toml")
        status = raw.get("status")
        if status not in db.STATUSES:
            raise ValueError(f"unknown status {status!r}" if status else "no status")
        if raw.get("id") != mid:
            raise ValueError(f"id {raw.get('id')!r} differs from the folder name")
        m = {k: text(raw.get(k)) for k in (
            "title", "kind", "strand", "prover", "reviewer", "notes", "source_commit", "lean_module",
            "review_waived", "upstream_review")}
        m |= {"id": mid, "status": status, "rows": texts(raw.get("rows")),
              "source_files": texts(raw.get("source_files"))}
        m["inputs"] = [{k: text(i.get(k)) for k in ("kind", "ref", "name", "type")}
                       for i in tables(raw.get("input", []), "input")]
        m["outputs"] = [{k: text(o.get(k)) for k in ("name", "type", "statement", "lean", "mathlib")}
                        for o in tables(raw.get("output", []), "output")]
        return m
    except (OSError, ValueError) as e:  # TOMLDecodeError and UnicodeDecodeError are ValueErrors
        return {"id": mid, "unreadable": f"{type(e).__name__}: {e}"}


def module_deps(m):
    return list(dict.fromkeys(i["ref"].split(".")[0] for i in m.get("inputs", []) if i["kind"] == "module"))


def link_modules(mods):
    """Add deps, used_by, blocked_by (inputs not accepted) and lean_waits (inputs not in Lean)."""
    state = {i: m.get("status", "unreadable") for i, m in mods.items()}
    for m in mods.values():
        m["deps"], m["used_by"], m["blocked_by"], m["lean_waits"] = module_deps(m), [], [], []
    for mid, m in mods.items():
        for d in m["deps"]:
            if d in mods:
                mods[d]["used_by"].append(mid)
            s = {"id": d, "status": state.get(d, "missing")}
            if m["status"] != "rejected" and s["status"] not in db.PROVED:
                m["blocked_by"].append(s)
            elif m["status"] == "accepted" and s["status"] == "accepted":
                m["lean_waits"].append(s)
    return mods


def module_files(root, m):
    out = []
    for p in sorted((root / "modules" / m["id"]).iterdir()):
        if MODULE_FILE.fullmatch(p.name) and p.is_file() and not p.is_symlink():
            out.append({"name": p.name, "mtime": p.stat().st_mtime})
    lean = lean_path(root, m)
    if lean and lean.is_file():
        out.append({"name": "lean", "path": str(lean.relative_to(root)), "mtime": lean.stat().st_mtime})
    return out


def lean_path(root, m):
    name = m.get("lean_module", "")
    return root / "lean" / (name.replace(".", "/") + ".lean") if LEAN_MODULE.fullmatch(name) else None


def load_modules(root):
    folder = root / "modules"
    if not folder.is_dir():
        raise FileNotFoundError("modules/ is missing")
    mods = {p.name: read_module(p) for p in sorted(folder.iterdir())
            if p.is_dir() and MODULE_ID.fullmatch(p.name)}
    link_modules(mods)
    for m in mods.values():
        try:
            m["files"] = module_files(root, m)
        except OSError:
            m["files"] = []
    return mods


def count(mods):
    """Counts by status, with unreadable modules counted apart from every status."""
    n = dict.fromkeys(db.STATUSES, 0) | {"unreadable": 0}
    for m in mods:
        n[m.get("status", "unreadable")] += 1
    return n


def strand_names(root):
    """[(id, description)] in the order of STRANDS.md."""
    try:
        return re.findall(r"^## ([a-z][\w-]*): (.+)$", (root / "STRANDS.md").read_text(), flags=re.M)
    except (OSError, ValueError):
        return []


# databases ------------------------------------------------------------------
def load_tables(root):
    """Notation, definitions and truths by id, and the files that could not be read."""
    out, bad = {}, []
    for key, folder in (("notation", "notation"), ("definition", "definitions"), ("truth", "truths")):
        entries = out[key] = {}
        for p in sorted((root / "db" / folder).glob("*.toml")):
            try:
                for e in tables(db.load(p).get(key, []), key):
                    if text(e.get("id")):
                        entries[e["id"]] = e
            except (OSError, ValueError) as e:
                bad.append(f"{p.relative_to(root)}: {e}")
    return out, bad


# LaTeX ----------------------------------------------------------------------
SYMBOLS = dict(p.split("=") for p in (
    "in=∈ notin=∉ ni=∋ le=≤ leq=≤ ge=≥ geq=≥ ne=≠ neq=≠ to=→ rightarrow=→ leftarrow=← mapsto=↦ downarrow=↓ "
    "uparrow=↑ Rightarrow=⇒ Leftrightarrow=⇔ iff=⇔ sum=∑ prod=∏ int=∫ cdot=· cdots=⋯ dots=… ldots=… "
    "colon=: infty=∞ otimes=⊗ bigotimes=⨂ oplus=⊕ bigoplus=⨁ times=× pm=± mp=∓ subset=⊂ subseteq=⊆ supset=⊃ "
    "supseteq=⊇ cap=∩ cup=∪ bigcup=⋃ bigcap=⋂ sqcup=⊔ setminus=∖ circ=∘ cong=≅ simeq=≃ sim=∼ approx=≈ "
    "equiv=≡ perp=⊥ vee=∨ wedge=∧ ell=ℓ partial=∂ nabla=∇ forall=∀ exists=∃ emptyset=∅ varnothing=∅ "
    "lfloor=⌊ rfloor=⌋ lceil=⌈ rceil=⌉ langle=⟨ rangle=⟩ lVert=‖ rVert=‖ Vert=‖ lvert=| rvert=| mid=| "
    "star=⋆ ast=∗ dagger=† prec=≺ succ=≻ ll=≪ gg=≫ hbar=ℏ neg=¬ bullet=• propto=∝ mod=mod "
    "alpha=α beta=β gamma=γ delta=δ epsilon=ϵ varepsilon=ε zeta=ζ eta=η theta=θ vartheta=ϑ iota=ι kappa=κ "
    "lambda=λ mu=μ nu=ν xi=ξ pi=π rho=ρ varrho=ϱ sigma=σ tau=τ upsilon=υ phi=ϕ varphi=φ chi=χ psi=ψ omega=ω "
    "Gamma=Γ Delta=Δ Theta=Θ Lambda=Λ Xi=Ξ Pi=Π Sigma=Σ Phi=Φ Psi=Ψ Omega=Ω Upsilon=Υ").split())
RELATIONS = set("∈∉∋≤≥≠→←↦⇒⇔⊂⊆⊃⊇≅≃∼≈≡≺≻≪≫=<>∧∨∪∩⊔∖⊗⊕×±")
FUNCTIONS = set("sin cos tan exp log ln det dim ker max min sup inf lim deg arg tr liminf limsup sinh cosh tanh".split())
BB = dict(zip("CRZNQT", "ℂℝℤℕℚ𝕋"))
SCRIPT = dict(zip("ABCDEFGHIJKLMNOPQRSTUVWXYZ", "𝒜ℬ𝒞𝒟ℰℱ𝒢ℋℐ𝒥𝒦ℒℳ𝒩𝒪𝒫𝒬ℛ𝒮𝒯𝒰𝒱𝒲𝒳𝒴𝒵"))
FRAK = dict(zip("abcdefghijklmnopqrstuvwxyzABDEFG", "𝔞𝔟𝔠𝔡𝔢𝔣𝔤𝔥𝔦𝔧𝔨𝔩𝔪𝔫𝔬𝔭𝔮𝔯𝔰𝔱𝔲𝔳𝔴𝔵𝔶𝔷𝔄𝔅𝔇𝔈𝔉𝔊"))
ACCENTS = {"hat": "\u0302", "widehat": "\u0302", "tilde": "\u0303", "widetilde": "\u0303", "bar": "\u0304",
           "overline": "\u0304", "dot": "\u0307", "vec": "\u20d7"}
SPACES = {",": "\u2009", ";": " ", ":": " ", "!": "", " ": " ", "quad": "\u2003", "qquad": "\u2003\u2003",
          "\\": "\n"}
DROPPED = set("left right big Big bigg Bigg bigl bigr Bigl Bigr limits nolimits displaystyle rm".split())
TOKEN = re.compile(r"\\([A-Za-z]+)\s*|\\(.)|(\$\$?)|\s+|(.)", re.S)


class Tex:
    """LaTeX to a small subset of HTML by substitution. Commands it does not know stay visible as source."""

    def __init__(self, notation):
        self.macros = {}
        for n in notation.values():
            if text(n.get("macro")).startswith("\\") and not n.get("builtin") and text(n.get("latex")):
                self.macros[n["macro"][1:]] = (n["args"] if isinstance(n.get("args"), int) else 0, n["latex"])

    def html(self, source):
        try:
            return self.run(self.tokens(source), False, 0).strip()
        except (RecursionError, IndexError):
            return html.escape(source)

    @staticmethod
    def tokens(source):
        out = []
        for t in TOKEN.finditer(source):
            if t[1]:
                out.append(("cmd", t[1]))
            elif t[2]:
                out.append(("cmd", t[2]))
            elif t[3]:
                out.append(("math", t[3]))
            elif t[4]:
                out.append(("chr", t[4]))
            else:
                out.append(("chr", " "))
        return out

    @staticmethod
    def arg(toks, i):
        """The argument starting at i, as (tokens, next index)."""
        while i < len(toks) and toks[i] == ("chr", " "):
            i += 1
        if i >= len(toks):
            return [], i
        if toks[i] != ("chr", "{"):
            return [toks[i]], i + 1
        depth, j = 1, i + 1
        while j < len(toks) and depth:
            depth += {"{": 1, "}": -1}.get(toks[j][1], 0) if toks[j][0] == "chr" else 0
            j += 1
        return toks[i + 1:j - 1 if not depth else j], j

    def run(self, toks, math, depth):
        if depth > 40:
            raise RecursionError
        out, i = [], 0
        while i < len(toks):
            kind, v = toks[i]
            i += 1
            if kind == "math":
                math = not math
                if v == "$$":
                    out.append('<span class="dm">' if math else "</span>")
            elif kind == "chr":
                if v in "^_" and (math or (i < len(toks) and toks[i] == ("chr", "{"))):
                    a, i = self.arg(toks, i)
                    tag = "sup" if v == "^" else "sub"
                    out.append(f"<{tag}>{self.run(a, True, depth + 1)}</{tag}>")
                elif v in "{}":
                    pass
                elif v == "~" or (v == " " and not math):
                    out.append(" ")
                elif v == " " or (v == "&" and math):
                    out.append(" " if v == "&" else "")
                elif math:
                    out.append(self.mathchar(v))
                else:
                    out.append({"`": "‘", "'": "’"}.get(v, html.escape(v)))
            else:
                s, i, math = self.command(v, toks, i, math, depth + 1)
                out.append(s)
        return "".join(out)

    @staticmethod
    def mathchar(v):
        if v == "-":
            return "−"
        if v == "'":
            return "′"
        if v in RELATIONS:
            return f" {html.escape(v)} "
        return f"<i>{v}</i>" if v.isascii() and v.isalpha() else html.escape(v)

    def command(self, v, toks, i, math, depth):
        def arg(m=math):
            nonlocal i
            a, i = self.arg(toks, i)
            return self.run(a, m, depth)

        def plain():
            nonlocal i
            a, i = self.arg(toks, i)
            return "".join(("\\" if k == "cmd" else "") + t for k, t in a)

        def group(s):  # parentheses around a fraction part that is more than one symbol
            return s if len(re.sub(r"<[^>]*>|&\w+;", "", s).strip()) <= 1 or s.isdigit() else f"({s.strip()})"

        if v in self.macros:
            n, latex = self.macros[v]
            args = []
            for _ in range(n):
                a, i = self.arg(toks, i)
                args.append(a)
            body, j, raw = [], 0, self.tokens(latex)
            while j < len(raw):
                if raw[j] == ("chr", "#") and j + 1 < len(raw) and raw[j + 1][1].isdigit():
                    k = int(raw[j + 1][1])
                    body += args[k - 1] if 0 < k <= len(args) else []
                    j += 2
                else:
                    body.append(raw[j])
                    j += 1
            # a macro's own scripts would otherwise attach to nothing
            return self.run(body, True, depth), i, math
        if v in SYMBOLS:
            s = SYMBOLS[v]
            return (f" {s} " if s in RELATIONS else s), i, math
        if v in FUNCTIONS:
            gap = "" if i < len(toks) and toks[i][1] in "(_^" else " "
            return " " + v + gap, i, math
        if v in SPACES:
            return SPACES[v], i, math
        if v in DROPPED:
            return "", i, math
        if v in ("frac", "tfrac", "dfrac"):
            a, b = arg(), arg()
            return f'<span class="fr"><span>{a}</span><span>{b}</span></span>', i, math
        if v in ("binom", "tbinom"):
            a, b = arg(), arg()
            return f"({a} choose {b})", i, math
        if v == "sqrt":
            return f"√{group(arg())}", i, math
        if v in ("mathbb", "mathcal", "mathfrak"):
            s, table = plain(), {"mathbb": BB, "mathcal": SCRIPT, "mathfrak": FRAK}[v]
            return "".join(table.get(c, html.escape(c)) for c in s), i, math
        if v in ("mathrm", "operatorname", "mathsf", "text", "textrm"):
            s = arg(False)
            gap = "\u2009" if v == "operatorname" and i < len(toks) and (toks[i][0] == "cmd" or toks[i][1].isalpha()) else ""
            return f"<span>{s}</span>{gap}", i, math
        if v in ("mathbf", "textbf", "boldsymbol"):
            return f"<b>{arg(False)}</b>", i, math
        if v in ("emph", "textit"):
            return f"<em>{arg()}</em>", i, math
        if v in ACCENTS:
            s = arg()
            one = len(re.sub(r"<[^>]*>", "", s)) == 1
            return (re.sub(r"(>?)([^<>])(</|$)", r"\1\2" + ACCENTS[v] + r"\3", s, count=1) if one
                    else f'<span class="ol">{s}</span>'), i, math
        if v in ("dref", "mref", "tref"):
            return f'<span class="ref">{html.escape(plain())}</span>', i, math
        if v in ("begin", "end"):
            name = plain()
            return {("begin", "cases"): "{ ", ("begin", "pmatrix"): "(", ("end", "pmatrix"): ")"}.get(
                (v, name), ""), i, math
        if v in "{}_#&%$":
            return html.escape(v), i, math
        return f"<code>\\{html.escape(v)}</code>", i, math


# roadmap and upstream register ---------------------------------------------
def roadmap_data(raw, stars, mods, by_row, entries, tex):
    if mods is None:
        raise ValueError("module statuses are unavailable")
    items = []
    for item in tables(raw.get("item", []), "item"):
        if not text(item.get("id")):
            raise ValueError("a roadmap item has no id")
        for field in ("rows", "modules", "definitions", "truths", "needs", "planned"):
            if field in item and texts(item[field]) != item[field]:
                raise ValueError(f"roadmap item {item['id']}: {field} must be an array of ids")
        ids = dict.fromkeys(item.get("modules", []))
        for row in item.get("rows", []):
            ids.update(dict.fromkeys(by_row.get(row, [])))
        # A planned module that exists counts for the item, and only the others are still planned.
        planned = item.get("planned", [])
        ids.update(dict.fromkeys(p for p in planned if p in mods))
        modules = [{"id": mid, "status": mods[mid].get("status", "unreadable")} for mid in ids]
        definitions = [{"id": did, "lean_status": entries["definition"][did]["lean_status"]}
                       for did in item.get("definitions", [])]
        truths = [{"id": tid, "status": entries["truth"][tid]["status"]} for tid in item.get("truths", [])]
        coverage = item["coverage"]
        if not modules and (coverage == "none" or not (definitions or truths)):
            state = "missing"
        elif (coverage == "all" and all(m["status"] == "verified" for m in modules)
              and all(d["lean_status"] in ("project", "mathlib") for d in definitions)
              and all(t["status"] == "blessed" for t in truths)):
            state = "done"
        else:
            state = "part"
        items.append(item | {"planned": [p for p in planned if p not in mods],
                             "resolved_modules": modules, "resolved_definitions": definitions,
                             "resolved_truths": truths, "state": state,
                             "title_html": tex.html(item["title"]), "note_html": tex.html(item.get("note", ""))})
    return {"stars": [s | {"statement_html": tex.html(s["statement"])} for s in stars], "items": items}


def register_data(star_ids, by_row):
    head = upstream.git("rev-parse", "--short", "HEAD").strip()
    register = upstream.rows(upstream.git("show", f"{head}:research/README.md"))
    if not register:
        raise ValueError("no rows in the upstream register")
    grouped = {}
    for label in register:
        prefix = re.match(r"[A-Z]+", label)
        if prefix:
            grouped.setdefault(prefix[0], []).append(label)

    depths = {sid: upstream.closure(register, sid) if sid in register else None for sid in star_ids}

    def counts(labels):
        reviewed = [r for r in labels if register[r][4] == "reviewed"]
        per_star = {}
        for sid, graph in depths.items():
            closure = [r for r in labels if r in graph] if graph is not None else None
            per_star[sid] = ({"rows": len(closure), "with_module": sum(r in by_row for r in closure)}
                             if closure is not None else None)
        return {"reviewed": len(reviewed), "with_module": sum(r in by_row for r in reviewed), "closures": per_star}

    return {"head": head, "series": [{"series": s} | counts(ls) for s, ls in grouped.items()],
            "total": counts(register),
            "closures": {sid: [{"label": r, "status": register[r][4], "claim": register[r][1][:160],
                                "depth": depth, "modules": by_row.get(r, [])} for r, depth in graph.items()]
                         if graph is not None else None for sid, graph in depths.items()}}


# git ------------------------------------------------------------------------
class Git:
    def __init__(self, root):
        self.root = root
        self.blobs, self.points, self.branch_files = {}, {}, {}

    def __call__(self, *args, cwd=None, stdin=None):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}  # land.sh sets an index
        r = subprocess.run(["git", "--no-optional-locks", "-c", "core.quotepath=off", *args],
                           cwd=cwd or self.root, env=env, input=stdin, capture_output=True, timeout=20)
        if r.returncode:
            raise RuntimeError(f"git {args[0]}: {r.stderr.decode(errors='replace').strip()[:300]}")
        return r.stdout

    def lines(self, *args, **kw):
        return self(*args, **kw).decode(errors="replace").splitlines()

    def changes(self, cwd=None):
        """Uncommitted files as [{path, state, mtime}], without untracked files of TOOL_DIRS."""
        out, parts = [], self("status", "--porcelain=v1", "-z", "-uall", cwd=cwd).decode(
            errors="replace").split("\0")
        i = 0
        while i < len(parts) and parts[i]:
            code, path = parts[i][:2], parts[i][3:]
            i += 2 if "R" in code or "C" in code else 1
            if code == "??" and path.startswith(TOOL_DIRS):
                continue
            try:
                mtime = (Path(cwd or self.root) / path).stat().st_mtime
            except OSError:
                mtime = None
            state = "new" if code == "??" else "deleted" if "D" in code else "changed"
            out.append({"path": path, "state": state, "mtime": mtime})
        return out

    def commits(self, n=30):
        out = []
        for line in self.lines("log", f"-{n}", "--format=%h%x09%ct%x09%an%x09%s", "main"):
            h, t, author, subject = line.split("\t", 3)
            out.append({"hash": h, "time": int(t), "author": author, "subject": subject})
        return out

    def branches(self):
        """Local branches and worktrees with work that is not on main. Idle ones are only counted."""
        main = self.lines("rev-parse", "main")[0]
        trees, cur = {}, {}
        for line in self.lines("worktree", "list", "--porcelain") + [""]:
            key, _, val = line.partition(" ")
            if not line:
                if cur.get("worktree") and Path(cur["worktree"]).resolve() != self.root:
                    trees[cur.get("branch", "").removeprefix("refs/heads/") or cur["worktree"]] = cur["worktree"]
                cur = {}
            else:
                cur[key] = val
        rows = {}
        for line in self.lines("for-each-ref", "refs/heads",
                               "--format=%(refname:short)%09%(objectname)%09%(committerdate:unix)%09%(ahead-behind:main)"):
            name, sha, when, ab = line.split("\t")
            if name != "main":
                ahead, behind = map(int, ab.split())
                rows[name] = {"branch": name, "sha": sha, "time": int(when), "ahead": ahead, "behind": behind,
                              "files": self.files_of(main, sha) if ahead else []}

        def dirty(item):
            try:
                return item[0], self.changes(cwd=item[1]), None
            except (RuntimeError, OSError, subprocess.TimeoutExpired) as e:
                return item[0], [], str(e)
        with ThreadPoolExecutor(8) as pool:
            for name, files, err in pool.map(dirty, trees.items()):
                row = rows.setdefault(name, {"branch": name, "time": None, "ahead": None, "behind": None,
                                             "files": [], "detached": True})
                row |= {"worktree": trees[name], "uncommitted": files, "error": err}
        busy = [r for r in rows.values() if r["ahead"] or r.get("uncommitted") or r.get("error") or r.get("detached")]
        key = lambda r: max([r["time"] or 0] + [f["mtime"] or 0 for f in r.get("uncommitted", [])])  # noqa: E731
        return {"active": sorted(busy, key=key, reverse=True), "idle": len(rows) - len(busy)}

    def files_of(self, main, sha):
        key = (main, sha)
        if key not in self.branch_files:
            self.branch_files = {k: v for k, v in self.branch_files.items() if k[0] == main}
            self.branch_files[key] = self.lines("diff", "--name-only", f"{main}...{sha}")
        return self.branch_files[key]

    def history(self):
        """Counts by strand and status at every first-parent commit of main that touched modules/."""
        shas = [line.split() for line in self.lines(
            "log", "--first-parent", "--reverse", "--format=%H %ct", "main", "--", "modules")]
        new = [s for s, _ in shas if s not in self.points]
        for sha in new:
            tree = {}
            for line in self.lines("ls-tree", "-r", sha, "--", "modules"):
                meta, path = line.split("\t", 1)
                if t := re.fullmatch(r"modules/([^/]+)/module\.toml", path):
                    tree[t[1]] = meta.split()[2]
            self.points[sha] = tree
        self.read_blobs({b for s in new for b in self.points[s].values()} - self.blobs.keys())
        series = []
        for sha, when in shas:
            n = {}
            for blob in self.points[sha].values():
                status, strand = self.blobs[blob]
                per = n.setdefault(strand or "no strand", {})
                per[status] = per.get(status, 0) + 1
            series.append({"hash": sha[:7], "time": int(when), "counts": n})
        head = {mid: {"status": self.blobs[b][0], "strand": self.blobs[b][1]}
                for mid, b in (self.points[shas[-1][0]] if shas else {}).items()}
        return series, head

    def read_blobs(self, blobs):
        if not blobs:
            return
        order = sorted(blobs)
        data, pos = self("cat-file", "--batch", stdin="\n".join(order).encode() + b"\n"), 0
        for b in order:
            end = data.index(b"\n", pos)
            size = int(data[pos:end].split()[2])
            try:
                m = tomllib.loads(data[end + 1:end + 1 + size].decode())
                status = m.get("status") if m.get("status") in db.STATUSES else "unreadable"
                self.blobs[b] = status, text(m.get("strand"))
            except ValueError:
                self.blobs[b] = "unreadable", ""
            pos = end + 2 + size


# quota and threads ----------------------------------------------------------
def quota(directory, now):
    out = []
    for p in pace.PROVIDERS:
        checked, windows = pace.load_snapshot(directory, p)
        rows = []
        for w in pace.select_windows(p, windows):
            a = pace.assess(w, now, checked)
            rows.append({k: a[k] for k in ("label", "short", "used", "elapsed", "gap", "reset_passed")}
                        | {"resets_at": (now + a["to_reset"]).timestamp() if a["to_reset"] is not None else None})
        out.append({"provider": p, "checked_at": checked.timestamp() if checked else None, "windows": rows})
    return {"providers": out, "stale_minutes": pace.STALE_MINS}


def threads(path, root):
    """T3's own record of this project's threads: titles, parents and run status only."""
    con = sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True, timeout=1)
    try:
        con.execute("PRAGMA query_only = 1")
        marks = ",".join("?" * len(ACTIVE_RUNS))
        rows = con.execute(f"""
            SELECT t.thread_id, t.title, t.updated_at,
                   json_extract(t.payload_json, '$.lineage.parentThreadId'),
                   json_extract(t.payload_json, '$.worktreePath'),
                   json_extract(t.payload_json, '$.modelSelection.model'),
                   (SELECT r.status || '|' || r.requested_at FROM orchestration_v2_projection_runs r
                    WHERE r.thread_id = t.thread_id AND r.status IN ({marks}) ORDER BY r.ordinal DESC LIMIT 1)
            FROM orchestration_v2_projection_threads t
            JOIN projection_projects p ON p.project_id = t.project_id
            WHERE p.workspace_root = ? AND p.deleted_at IS NULL AND t.deleted_at IS NULL
            ORDER BY t.updated_at DESC""", (*ACTIVE_RUNS, str(root))).fetchall()
    finally:
        con.close()
    if not rows:
        raise LookupError("T3 lists no threads for this folder")
    return thread_rows(rows)


def thread_rows(rows):
    stamp = lambda s: t.timestamp() if (t := pace.parse_time(s)) else None  # noqa: E731
    by_id = {r[0]: r for r in rows}

    def strand(tid, seen=()):
        r = by_id.get(tid)
        if not r or tid in seen:
            return ""
        t = re.search(r"\bstrand (\w+)", r[1] or "")
        return t[1] if t else strand(r[3], (*seen, tid))
    out = []
    for tid, title, updated, _, tree, model, run in rows:
        status, _, since = (run or "").partition("|")
        out.append({"title": title, "strand": strand(tid), "worktree": tree, "model": model,
                    "lead": bool(re.search(r"\bstrand \w+", title or "")),
                    "active": status, "since": stamp(since), "updated": stamp(updated)})
    return out


# state ----------------------------------------------------------------------
class State:
    def __init__(self, root=db.ROOT, quota_dir=pace.DEFAULT_DIR, t3=T3_DB):
        self.root, self.quota_dir, self.t3 = Path(root).resolve(), Path(quota_dir), Path(t3)
        self.git = Git(self.root)
        self.lock = threading.Lock()
        self.cached, self.at = None, -1e9
        self.failed = {}

    def get(self):
        with self.lock:
            if time.monotonic() - self.at > MAX_AGE:
                self.cached = json.dumps(self.compute(), ensure_ascii=False).encode()
                self.at = time.monotonic()
            return self.cached

    def compute(self):
        sources = []

        def source(name, fn, default=None):
            try:
                value, warn = fn(), None
                self.failed.pop(name, None)
            except Exception as e:  # a broken source must not take the page down
                value, warn = default, f"{type(e).__name__}: {e}"
                self.failed.setdefault(name, time.time())
            sources.append({"name": name, "error": warn, "since": self.failed.get(name)})
            return value

        mods = source("modules", lambda: load_modules(self.root))
        dbs = source("databases", lambda: load_tables(self.root))
        hist = source("history", self.git.history)
        changes = source("uncommitted files", self.git.changes)
        commits = source("commits", self.git.commits)
        branches = source("branches", self.git.branches)
        quotas = source("quota", lambda: quota(self.quota_dir, datetime.now(timezone.utc)))
        runs = source("T3 threads", lambda: threads(self.t3, self.root))
        entries, bad = dbs or ({"notation": {}, "definition": {}, "truth": {}}, [])
        if bad:
            sources[1]["error"] = "; ".join(bad)
        tex = Tex(entries["notation"])
        by_row = upstream.modules_by_row((mods or {}).values())
        star_ids = []

        def roadmap():
            raw = db.load(self.root / "roadmap.toml")
            stars = tables(raw.get("star", []), "star")
            if not all(text(s.get("id")) for s in stars):
                raise ValueError("a roadmap star has no id")
            star_ids.extend(s["id"] for s in stars)
            return roadmap_data(raw, stars, mods, by_row, entries, tex)

        def register():
            if mods is None:
                raise ValueError("module rows are unavailable")
            return register_data(star_ids, by_row)

        road = source("roadmap", roadmap)
        upstream_register = source("upstream register", register)
        series, head = hist or (None, {})
        if mods is not None:
            self.finish(mods, entries, head, hist is not None, changes or [])
        out = {"generated_at": time.time(), "sources": sources, "statuses": db.STATUSES, "proved": db.PROVED,
               "modules": list(mods.values()) if mods is not None else None,
               "strands": self.strands(mods or {}), "history": series, "commits": commits,
               "changes": None if changes is None else [c for c in changes if c["path"].startswith("modules/")],
               "other_changes": None if changes is None else sum(
                   not c["path"].startswith("modules/") for c in changes),
               "branches": branches, "quota": quotas, "threads": runs,
               "roadmap": road, "upstream_register": upstream_register}
        used = {(i["kind"], i["ref"]) for m in (mods or {}).values() for i in m.get("inputs", [])}
        out["definitions"] = {k: {"title": text(e.get("term")), "html": tex.html(text(e.get("statement"))),
                                  "source": text(e.get("statement")), "lean": text(e.get("lean")),
                                  "note": text(e.get("lean_status"))}
                              for k, e in entries["definition"].items() if ("definition", k) in used}
        out["truths"] = {k: {"title": f"{text(e.get('source'))}, {text(e.get('locator'))}".strip(", "),
                             "html": tex.html(text(e.get("statement"))), "source": text(e.get("statement")),
                             "lean": text(e.get("lean")), "note": text(e.get("status"))}
                         for k, e in entries["truth"].items() if ("truth", k) in used}
        return out

    @staticmethod
    def finish(mods, entries, head, have_head, changes):
        tex = Tex(entries["notation"])
        for mid, m in mods.items():
            h = head.get(mid, {})
            m["head_status"] = h.get("status") if have_head else None
            m["in_head"] = mid in head if have_head else None
            if "unreadable" in m:
                m["strand"], m["title"] = h.get("strand", ""), ""
            m["title_html"] = tex.html(m["title"])
            m["uncommitted"] = [c["path"].split("/", 2)[2] for c in changes
                                if c["path"].startswith(f"modules/{mid}/")]
            for o in m.get("outputs", []):
                o["html"] = tex.html(o["statement"])

    def strands(self, mods):
        known = strand_names(self.root)
        names = [n for n, _ in known]
        extra = sorted({m.get("strand", "") for m in mods.values()} - set(names))
        return [{"id": s, "about": a, "counts": count([m for m in mods.values() if m.get("strand", "") == s]),
                 "blocked": sum(bool(m["blocked_by"]) for m in mods.values() if m.get("strand", "") == s),
                 "waived": sum(m.get("status") == "accepted" and bool(m["review_waived"] or m["upstream_review"])
                               for m in mods.values() if m.get("strand", "") == s)}
                for s, a in known + [(e, "") for e in extra]]


def module_file(root, mid, name):
    """The path of one servable file of one module, or None."""
    if not (MODULE_ID.fullmatch(mid) and (name == "lean" or MODULE_FILE.fullmatch(name))):
        return None
    folder = root / "modules" / mid
    if name == "lean":
        p, base = lean_path(root, read_module(folder)), root / "lean" / "CftAnyons"
    else:
        p, base = folder / name, folder
    if p is None or not p.is_file() or not base.resolve().is_relative_to(root.resolve()):
        return None
    return p if p.resolve().is_relative_to(base.resolve()) else None


# server ---------------------------------------------------------------------
def host_allowed(header):
    """Only localhost or a bare address. A foreign name could be a web page rebinding DNS to this port."""
    name = urlsplit("//" + (header or "")).hostname or ""
    if name == "localhost":
        return True
    try:
        ipaddress.ip_address(name)
        return True
    except ValueError:
        return False


class Handler(BaseHTTPRequestHandler):
    state = None
    protocol_version = "HTTP/1.1"

    def do_GET(self):
        if not host_allowed(self.headers.get("Host")):
            return self.send(403, "text/plain", b"open this page by address, not by name\n")
        path = unquote(urlsplit(self.path).path)
        if path in ASSETS:
            name, kind = ASSETS[path]
            return self.send(200, kind, (Path(__file__).resolve().parent / "dashboard" / name).read_bytes())
        if path == "/api/state":
            try:
                return self.send(200, "application/json", self.state.get())
            except Exception as e:  # reported on the page
                return self.send(500, "text/plain", f"{type(e).__name__}: {e}\n".encode())
        if t := re.fullmatch(r"/file/([^/]+)/([^/]+)", path):
            if p := module_file(self.state.root, t[1], t[2]):
                try:
                    return self.send(200, "text/plain", p.read_bytes())
                except OSError:
                    pass
        self.send(404, "text/plain", b"not found\n")

    def send(self, code, kind, body):
        zipped = len(body) > 2000 and "gzip" in self.headers.get("Accept-Encoding", "")
        if zipped:
            body = gzip.compress(body, 5)
        self.send_response(code)
        self.send_header("Content-Type", kind + "; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        if zipped:
            self.send_header("Content-Encoding", "gzip")
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Content-Security-Policy", "default-src 'none'; script-src 'self'; style-src 'self' "
                         "'unsafe-inline'; connect-src 'self'; img-src data:; base-uri 'none'; form-action 'none'")
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *args):
        pass


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--host", default="127.0.0.1")
    p.add_argument("--port", type=int, default=PORT)
    p.add_argument("--root", default=str(db.ROOT), help="repo to show")
    p.add_argument("--json", action="store_true", help="print the data once and exit")
    args = p.parse_args(argv)
    Handler.state = State(args.root)
    if args.json:
        print(Handler.state.get().decode())
        return
    ThreadingHTTPServer.daemon_threads = True
    server = ThreadingHTTPServer((args.host, args.port), Handler)
    print(f"http://{args.host}:{args.port}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
