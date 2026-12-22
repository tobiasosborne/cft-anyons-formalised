#!/usr/bin/env python3
"""The notation, definition, truth and module databases: check them and build what derives from them.

    python3 scripts/db.py check            # every rule below, exit 1 on any error
    python3 scripts/db.py build            # rewrite tex/macros.tex, tex/all.tex and dag.md
    python3 scripts/db.py show ID          # the complete context of one module, for a brief
    python3 scripts/db.py accept ID        # lock interface and Lamport proof by hash
    python3 scripts/db.py ready            # modules whose module inputs allow the next step

Rules checked: ids are unique and references resolve; the graph has no cycle; every \\mref, \\dref
and \\tref in a proof is declared in the interface; proofs define no macros and avoid the banned
spellings of the notation database; accepted modules use only blessed truths and accepted modules
and are unchanged since acceptance; public Lean definitions are registered; Lean imports agree
with the declared inputs; derived files are current.
"""
import hashlib
import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STATUSES = ("open", "prose", "draft", "accepted", "lean", "verified", "rejected")
PROVED = ("accepted", "lean", "verified")
WAIVER_STEPS = 20  # a module whose Lamport review is waived has at most this many steps
LEAN_KINDS = r"(?:def|structure|class|abbrev|inductive|notation|infixl?|infixr|prefix|postfix|opaque)"


SIGNATURES = "db/truths/mathlib-signatures.txt"


def is_mathlib(truth):
    return truth.get("source", "").startswith("Mathlib")


def truth_names(truth):
    """The Lean names of a Mathlib truth. A literature truth has none."""
    return [n.strip() for n in truth.get("lean", "").split(",") if n.strip()] if is_mathlib(truth) else []


def load(path):
    with open(path, "rb") as f:
        return tomllib.load(f)


def lean_imports(lean, mod):
    """The project files that a Lean file imports directly."""
    p = lean / (mod.replace(".", "/") + ".lean")
    text = p.read_text() if p.exists() else ""
    return re.findall(r"^(?:public )?import (CftAnyons\.\S+)", text, flags=re.M)


class DB:
    def __init__(self, root=ROOT):
        self.root = Path(root)
        self.errors = []
        self.notation = self.table("notation")
        self.definitions = self.table("definition", "definitions")
        self.truths = self.table("truth", "truths")
        sig = self.root / SIGNATURES
        parts = re.split(r"^## (.+)\n", sig.read_text() if sig.exists() else "", flags=re.M)[1:]
        self.signatures = {n.strip(): t.strip() for n, t in zip(parts[::2], parts[1::2])}
        self.modules = {}
        for p in sorted((self.root / "modules").glob("*/module.toml")):
            try:
                m = load(p)
            except tomllib.TOMLDecodeError as e:
                self.err(f"{p.parent.name}: module.toml does not parse: {e}")
                continue
            if m.get("id") != p.parent.name:
                self.err(f"{p.parent.name}: id {m.get('id')!r} differs from its directory")
            m["dir"] = p.parent
            self.modules[p.parent.name] = m

    def err(self, msg):
        self.errors.append(msg)

    def table(self, key, folder=None):
        """All entries of db/<folder>/*.toml. Files split the table by topic only."""
        out = {}
        for path in sorted((self.root / "db" / (folder or key)).glob("*.toml")):
            try:
                entries = load(path)
            except tomllib.TOMLDecodeError as e:
                self.err(f"{path.relative_to(self.root)} does not parse: {e}")
                continue
            for e in entries.get(key, []):
                if e["id"] in out:
                    self.err(f"{path.relative_to(self.root)}: duplicate id {e['id']}")
                out[e["id"]] = e
        return out

    # references -----------------------------------------------------------
    def outputs(self, mid):
        return {o["name"]: o for o in self.modules[mid].get("output", [])}

    def module_deps(self, mid):
        return [i["ref"].split(".")[0] for i in self.modules[mid].get("input", [])
                if i["kind"] == "module"]

    def order(self):
        """Topological order. Reports a cycle instead of looping."""
        state, out = {}, []

        def visit(m, trail):
            if state.get(m) == 2 or m not in self.modules:
                return
            if state.get(m) == 1:
                self.err("cycle: " + " -> ".join(trail[trail.index(m):] + [m]))
                return
            state[m] = 1
            for d in self.module_deps(m):
                visit(d, trail + [m])
            state[m] = 2
            out.append(m)
        for m in self.modules:
            visit(m, [])
        return out

    def digest(self, mid):
        """Hash of what a reviewer accepted: inputs, outputs and the Lamport proof."""
        m = self.modules[mid]
        h = hashlib.sha256()
        for part in ("input", "output"):
            for e in m.get(part, []):
                h.update(repr(sorted((k, v) for k, v in e.items() if k != "lean")).encode())
        p = m["dir"] / "lamport.tex"
        h.update(p.read_bytes() if p.exists() else b"")
        return h.hexdigest()

    # checks ---------------------------------------------------------------
    def check_entries(self):
        macros, terms = {}, {}
        for n in self.notation.values():
            for k in ("id", "macro", "latex", "reads", "type"):
                if k not in n:
                    self.err(f"notation {n['id']}: missing {k}")
            mac = n.get("macro")
            if mac in macros:
                self.err(f"notation {n['id']}: macro {mac} already used by {macros[mac]}")
            macros[mac] = n["id"]
        for d in self.definitions.values():
            for k in ("id", "term", "statement", "lean", "lean_status"):
                if k not in d:
                    self.err(f"definition {d['id']}: missing {k}")
            term = d.get("term", "").lower()
            if term in terms:
                self.err(f"definition {d['id']}: term already defined by {terms[term]}")
            terms[term] = d["id"]
            if d.get("lean_status") not in ("mathlib", "project", "todo"):
                self.err(f"definition {d['id']}: lean_status must be mathlib, project or todo")
            for u in d.get("uses", []):
                if u not in self.definitions and u not in self.notation:
                    self.err(f"definition {d['id']}: uses unknown entry {u}")
        for t in self.truths.values():
            for k in ("id", "statement", "source", "locator", "status"):
                if k not in t:
                    self.err(f"truth {t['id']}: missing {k}")
            if t.get("status") not in ("blessed", "candidate"):
                self.err(f"truth {t['id']}: status must be blessed or candidate")
            if t.get("status") == "blessed" and not t.get("checked_by"):
                self.err(f"truth {t['id']}: blessed without checked_by")
            if t.get("status") == "blessed" and is_mathlib(t):
                if not truth_names(t):
                    self.err(f"truth {t['id']}: names no Mathlib declaration in `lean`")
                for n in truth_names(t):
                    if n not in self.signatures:
                        self.err(f"truth {t['id']}: no signature for {n}, run scripts/signatures.py")

    def check_roadmap(self):
        try:
            roadmap = load(self.root / "roadmap.toml")
        except FileNotFoundError:
            return
        except (OSError, ValueError) as e:
            self.err(f"roadmap.toml: {e}")
            return

        def index(kind):
            entries = roadmap.get(kind, [])
            if not isinstance(entries, list):
                self.err(f"roadmap.toml: {kind} must be an array of tables")
                return {}
            out = {}
            for entry in entries:
                rid = entry.get("id") if isinstance(entry, dict) else None
                if not isinstance(rid, str) or not rid:
                    self.err(f"roadmap.toml: {kind} needs an id")
                    continue
                if rid in out:
                    self.err(f"roadmap.toml: duplicate {kind} id {rid}")
                out[rid] = entry
            return out

        stars, items = index("star"), index("item")
        references = (("needs", "item", items), ("modules", "module", self.modules),
                      ("definitions", "definition", self.definitions), ("truths", "truth", self.truths),
                      ("planned", "module", self.modules))
        for rid, item in items.items():
            at = f"roadmap.toml: item {rid}"
            star = item.get("star")
            if not isinstance(star, str) or star not in stars:
                self.err(f"{at}: unknown star {star!r}")
            for key, choices in (("kind", ("result", "definition", "literature")),
                                 ("coverage", ("none", "part", "all"))):
                if item.get(key) not in choices:
                    self.err(f"{at}: {key} must be {', '.join(choices[:-1])} or {choices[-1]}")
            for key, kind, entries in references:
                refs = item.get(key, [])
                if not isinstance(refs, list) or not all(isinstance(r, str) for r in refs):
                    self.err(f"{at}: {key} must be an array of ids")
                    continue
                for ref in refs:
                    # A planned id may exist already. It then counts as a module of the item.
                    if key != "planned" and ref not in entries:
                        self.err(f"{at}: unknown {kind} {ref}")

    def check_module(self, mid):
        m = self.modules[mid]
        st = m.get("status")
        if st not in STATUSES:
            self.err(f"{mid}: unknown status {st!r}")
        if not m.get("output"):
            self.err(f"{mid}: no output")
        names, declared = set(), {"module": set(), "definition": set(), "truth": set()}
        for i in m.get("input", []):
            kind, ref = i.get("kind"), i.get("ref", "")
            if kind not in declared:
                self.err(f"{mid}: input {i.get('name')}: unknown kind {kind!r}")
                continue
            for k in ("name", "type"):
                if not i.get(k) and kind == "module":
                    self.err(f"{mid}: input {ref}: missing {k}")
            if i.get("name") in names:
                self.err(f"{mid}: two inputs named {i['name']}")
            if i.get("name"):
                names.add(i["name"])
            declared[kind].add(ref)
            if kind == "module":
                dep, _, out = ref.partition(".")
                if dep not in self.modules:
                    self.err(f"{mid}: unknown module {dep}")
                elif out not in self.outputs(dep):
                    self.err(f"{mid}: {dep} has no output {out!r}")
                elif st in PROVED and self.modules[dep]["status"] not in PROVED:
                    self.err(f"{mid}: {st} but its input {dep} is {self.modules[dep]['status']}")
            elif kind == "definition" and ref not in self.definitions:
                self.err(f"{mid}: unknown definition {ref}")
            elif kind == "truth":
                if ref not in self.truths:
                    self.err(f"{mid}: unknown truth {ref}")
                elif st in PROVED and self.truths[ref]["status"] != "blessed":
                    self.err(f"{mid}: {st} but truth {ref} is not blessed")
        for o in m.get("output", []):
            for k in ("name", "type", "statement"):
                if not o.get(k):
                    self.err(f"{mid}: output {o.get('name')}: missing {k}")
        self.check_text(mid, declared)
        if st in PROVED:
            if not (m["dir"] / "lamport.tex").exists():
                self.err(f"{mid}: {st} without lamport.tex")
            if not list(m["dir"].glob("review-[0-9].md")) and not (
                    m.get("upstream_review") or m.get("review_waived")):
                self.err(f"{mid}: {st} without a review")
            if m.get("accepted_sha256") != self.digest(mid):
                self.err(f"{mid}: changed since acceptance, run a review and `db.py accept {mid}`")
        if m.get("review_waived"):
            self.check_waiver(mid)
        if st == "verified" and not (m.get("statements_checked") or (m["dir"] / "review-lean.md").exists()):
            self.err(f"{mid}: verified without statements_checked")

    def check_waiver(self, mid):
        """The Lamport review may be skipped only for a short module that follows reviewed prose, or
        that a brief of the advisor names (general mathematics, checked by Lean)."""
        m = self.modules[mid]
        by = str(m["review_waived"]).split()[0]
        lines = (self.root / by).read_text().splitlines() if by.startswith("briefs/") and (self.root / by).is_file() else []
        brief = any(x.strip().startswith("Review waived:") and f"`{mid}`" in x for x in lines)
        if not m.get("rows") and not brief:
            self.err(f"{mid}: review_waived without an upstream row")
        if any(i["kind"] == "truth" and not is_mathlib(self.truths.get(i["ref"], {}))
               for i in m.get("input", [])):
            self.err(f"{mid}: review_waived, but it uses a literature truth")
        p = m["dir"] / "lamport.tex"
        steps = len(re.findall(r"\\(?:step|qedstep)\{", p.read_text())) if p.exists() else 0
        if steps > WAIVER_STEPS:
            self.err(f"{mid}: review_waived with {steps} steps, at most {WAIVER_STEPS}")

    def check_text(self, mid, declared):
        m = self.modules[mid]
        own = {f"{mid}.{o['name']}" for o in m.get("output", [])}
        for name in ("lamport.tex", "prose.tex"):
            p = m["dir"] / name
            if not p.exists():
                continue
            text = re.sub(r"(?<!\\)%.*", "", p.read_text())
            for cmd, kind in (("mref", "module"), ("dref", "definition"), ("tref", "truth")):
                for ref in re.findall(r"\\%s\{([^}]*)\}" % cmd, text):
                    if ref not in declared[kind] and ref not in own:
                        self.err(f"{mid}/{name}: \\{cmd}{{{ref}}} is not a declared input")
            if re.search(r"\\(newcommand|renewcommand|providecommand|def|DeclareMathOperator)\b", text):
                self.err(f"{mid}/{name}: defines a macro")
            for raw in sorted(set(re.findall(
                    r"\\(mathbb|mathcal|mathfrak|mathscr|mathsf|mathbf|boldsymbol|operatorname)\b", text))):
                self.err(f"{mid}/{name}: raw \\{raw}, use a macro of the notation database")
            for n in self.notation.values():
                for bad in n.get("avoid", []):
                    if re.search(bad, text):
                        self.err(f"{mid}/{name}: banned spelling {bad!r}, use {n['macro']} ({n['id']})")

    def check_lean(self):
        lean = self.root / "lean"
        files = [p for p in (lean / "CftAnyons").rglob("*.lean")]
        known = {d["lean"] for d in self.definitions.values() if d.get("lean_status") == "project"}
        found = set()
        for p in files:
            body = re.sub(r"/-.*?-/", "", p.read_text(), flags=re.S)
            body = re.sub(r"--.*", "", body)
            ns = []
            for line in body.splitlines():
                if t := re.match(r"\s*namespace\s+(\S+)", line):
                    ns.append(t[1])
                elif (t := re.match(r"\s*end\s+(\S+)", line)) and ns and ns[-1] == t[1]:
                    ns.pop()
                t = re.match(r"\s*(?:@\[[^\]]*\]\s*)*((?:(?:noncomputable|protected|private|local|"
                             r"scoped|unsafe|partial|nonrec)\s+)*)" + LEAN_KINDS +
                             r"(?:\s+(?:inductive))?\s+([^\s:({\[]+)", line)
                inst = re.match(r"\s*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|protected|scoped)\s+)*instance\s+"
                                r"(?:\(priority[^)]*\)\s+)?([^\s:({\[]+)", line)
                if inst:  # may be registered by name, need not be
                    found.add(".".join(ns + [inst[1]]))
                if t and "private" not in t[1] and "local" not in t[1]:
                    full = ".".join(ns + [t[2]]).replace("_root_.", "")
                    found.add(full)
                    if full not in known and "ForMathlib" not in p.parts:
                        self.err(f"{p.relative_to(self.root)}: {full} is not in db/definitions/")
        for k in sorted(known - found):
            self.err(f"db/definitions/: Lean declaration {k} not found under lean/CftAnyons")
        self.check_imports(lean)

    def check_imports(self, lean):
        by_file = {m["lean_module"]: mid for mid, m in self.modules.items() if m.get("lean_module")}
        rules = {d["rules"] for d in self.definitions.values() if d.get("rules")}
        for p in (lean / "CftAnyons" / "Results").rglob("*.lean"):
            mod = ".".join(p.relative_to(lean).with_suffix("").parts)
            owner = mod.rsplit(".", 1)[0]  # Results/<Strand>/<Module>/<Part>.lean is a part of <Module>
            if mod not in by_file and mod not in rules and owner not in by_file:
                self.err(f"{mod}: belongs to no module and is not the `rules` file of a definition")
            for imp in lean_imports(lean, mod):
                part_of = imp.rsplit(".", 1)[0]
                if imp not in by_file and part_of in by_file and part_of not in (mod, owner):
                    self.err(f"{mod}: imports {imp}, a part of another module")
        for mod, mid in by_file.items():
            p = lean / (mod.replace(".", "/") + ".lean")
            if not p.exists():
                if self.modules[mid]["status"] in ("lean", "verified"):
                    self.err(f"{mid}: {p.relative_to(self.root)} is missing")
                continue
            # an output may be stated in the module's file or in one of its parts
            text = "\n".join(q.read_text() for q in [p, *sorted(p.with_suffix("").rglob("*.lean"))])
            deps = set(self.module_deps(mid))
            # follow imports through files that belong to no module, so that none hides a dependency
            todo, seen = [mod], {mod}
            while todo:
                for imp in lean_imports(lean, todo.pop()):
                    if imp in by_file:
                        if by_file[imp] not in deps:
                            self.err(f"{mid}: Lean file imports {by_file[imp]}, not a declared input")
                    elif imp not in seen:
                        seen.add(imp)
                        todo.append(imp)
            for o in self.modules[mid].get("output", []):
                if o.get("mathlib"):  # the output is a Mathlib theorem, do not restate it
                    continue
                leaf = o.get("lean", "").split(".")[-1]
                if self.modules[mid]["status"] in ("lean", "verified") and not (
                        leaf and re.search(r"\b(theorem|lemma|def|instance)\s+\S*%s\b" % re.escape(leaf), text)):
                    self.err(f"{mid}: output {o['name']} has no Lean declaration {o.get('lean')!r}")

    def check(self, derived=True):
        self.check_entries()
        self.check_roadmap()
        for mid in self.modules:
            self.check_module(mid)
        order = self.order()
        self.check_lean()
        if derived and not self.errors:
            for rel, text in self.derived(order).items():
                p = self.root / rel
                if not p.exists() or p.read_text() != text:
                    self.err(f"{rel} is stale, run `python3 scripts/db.py build`")
        return not self.errors

    # derived files ----------------------------------------------------------
    def derived(self, order):
        head = "% Generated by scripts/db.py from db/notation/. Do not edit.\n"
        mac = [head]
        for n in self.notation.values():
            if n.get("builtin"):
                continue
            args = f"[{n['args']}]" if n.get("args") else ""
            mac.append(f"\\newcommand{{{n['macro']}}}{args}{{{n['latex']}}}% {n['reads']}\n")
        allx = [head.replace("db/notation/", "modules/")]
        allx += [f"\\modulefile{{{m}}}\n" for m in order if (self.modules[m]["dir"] / "lamport.tex").exists()]
        return {"tex/macros.tex": "".join(mac), "tex/all.tex": "".join(allx), "dag.md": self.dag(order)}

    def dag(self, order):
        n = {s: sum(m["status"] == s for m in self.modules.values()) for s in STATUSES}
        out = ["# Argument DAG", "",
               "Generated by `scripts/db.py build`. Edit `modules/<id>/module.toml` instead.", "",
               "Only `accepted` rows have a reviewed proof. Where the Lamport review is waived, the review "
               "was of the upstream prose. Only `verified` rows are proved in Lean with a reviewed "
               "statement.", "",
               ", ".join(f"{v} {k}" for k, v in n.items() if v) or "No modules yet.", "",
               "| Module | Result | Rows | Inputs | Truths | Status |", "|---|---|---|---|---|---|"]
        for mid in order:
            m = self.modules[mid]
            deps = sorted({d for d in self.module_deps(mid)})
            tr = [i["ref"] for i in m.get("input", []) if i["kind"] == "truth"]
            out.append("| " + " | ".join([
                f"[{mid}](modules/{mid}/module.toml)", m["title"].replace("|", "\\|"),
                ", ".join(m.get("rows", [])), ", ".join(deps) or "none",
                ", ".join(tr) or "none",
                m["status"] + (" (Lamport review waived)" if m.get("review_waived") else "")]) + " |")
        out += ["", "```mermaid", "graph BT"]
        out += [f"  {mid}[\"{mid}<br/>{self.modules[mid]['status']}\"]" for mid in order]
        out += [f"  {d} --> {mid}" for mid in order for d in sorted(set(self.module_deps(mid)))]
        return "\n".join(out + ["```", ""])

    # views --------------------------------------------------------------------
    def show(self, mid):
        m = self.modules[mid]
        print((m["dir"] / "module.toml").read_text())
        print("# ---- definitions (with everything they use) ----")
        todo, seen = [i["ref"] for i in m.get("input", []) if i["kind"] == "definition"], []
        while todo:
            d = todo.pop(0)
            if d not in seen:
                seen.append(d)
                todo += self.definitions.get(d, {}).get("uses", [])
        for d in seen:
            e = self.definitions.get(d)
            if e:
                print(f"[{d}] {e['term']}: {e['statement'].strip()}\n    Lean: {e['lean']} ({e['lean_status']})")
            elif d in self.notation:
                e = self.notation[d]
                print(f"[{d}] {e['macro']} : {e['reads']} : {e['type']}")
        print("# ---- inputs ----")
        for i in m.get("input", []):
            if i["kind"] == "module":
                dep, _, o = i["ref"].partition(".")
                out = self.outputs(dep)[o]
                print(f"[{i['ref']}] ({self.modules[dep]['status']}) {out['statement'].strip()}\n"
                      f"    type: {out['type'].strip()}\n    Lean: {out.get('lean', 'none yet')}")
            elif i["kind"] == "truth":
                t = self.truths[i["ref"]]
                print(f"[{i['ref']}] ({t['status']}) {t['statement'].strip()}\n    {t['source']}, {t['locator']}")
                for n in truth_names(t):
                    print(f"    {self.signatures.get(n, n + ': no signature recorded')}")

    def accept(self, mid):
        p = self.modules[mid]["dir"] / "module.toml"
        text = p.read_text()
        line = f'accepted_sha256 = "{self.digest(mid)}"'
        if re.search(r"^accepted_sha256 = .*$", text, flags=re.M):
            text = re.sub(r"^accepted_sha256 = .*$", line, text, count=1, flags=re.M)
        else:
            text = re.sub(r"^(status = .*)$", r"\1\n" + line, text, count=1, flags=re.M)
        if self.modules[mid]["status"] not in PROVED:
            text = re.sub(r"^status = .*$", 'status = "accepted"', text, count=1, flags=re.M)
        p.write_text(text)

    def ready(self):
        for mid in self.order():
            m = self.modules[mid]
            deps = [self.modules[d]["status"] for d in self.module_deps(mid)]
            if m["status"] in ("open", "prose", "draft"):
                note = "" if all(d in PROVED for d in deps) else "  (acceptance waits for its inputs)"
                print(f"{mid}: {m['status']}, needs Lamport work{note}")
            elif m["status"] == "accepted":
                wait = [d for d in self.module_deps(mid) if self.modules[d]["status"] not in ("lean", "verified")]
                print(f"{mid}: accepted, needs Lean" + (f"  (waits for {', '.join(wait)})" if wait else ""))
            elif m["status"] == "lean":
                print(f"{mid}: needs its statement check")


def main(argv):
    cmd = argv[1] if len(argv) > 1 else "check"
    db = DB()
    if cmd == "build":
        for rel, text in db.derived(db.order()).items():
            (db.root / rel).write_text(text)
    elif cmd in ("show", "accept"):
        if len(argv) < 3 or argv[2] not in db.modules:
            sys.exit(f"unknown module {argv[2:]}")
        getattr(db, cmd)(argv[2])
        return
    elif cmd == "ready":
        db.ready()
        return
    elif cmd != "check":
        sys.exit(__doc__)
    ok = db.check(derived=cmd == "check")
    for e in db.errors:
        print("ERROR", e)
    print(f"{len(db.notation)} notations, {len(db.definitions)} definitions, {len(db.truths)} truths, "
          f"{len(db.modules)} modules: " + ("ok" if ok else f"{len(db.errors)} errors"))
    sys.exit(not ok)


if __name__ == "__main__":
    main(sys.argv)
