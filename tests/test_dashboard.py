"""The dashboard must count what is on disk, and say so when it cannot read something."""
import os
import subprocess
import sys
import tempfile
import threading
import unittest
from http.client import HTTPConnection
from http.server import ThreadingHTTPServer
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import dashboard  # noqa: E402


def module(mid, status, strand="carrier", deps=(), extra=""):
    text = (f'id = "{mid}"\ntitle = "T <b>{mid}</b>"\nkind = "lemma"\nstrand = "{strand}"\nstatus = "{status}"\n'
            f'rows = ["L1"]\n{extra}\n')
    for d in deps:
        text += f'[[input]]\nkind = "module"\nname = "{d}"\nref = "{d}.out"\ntype = "x"\n'
    return text + "[[output]]\nname = \"out\"\ntype = \"1 = 1\"\nstatement = '''$\\RR$ & <script>'''\n"


class Case(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve() / "repo"
        for d in ("notation", "definitions", "truths"):
            (self.root / "db" / d).mkdir(parents=True)
        (self.root / "db/notation/core.toml").write_text(
            "[[notation]]\nid = \"real\"\nmacro = '\\RR'\nlatex = '\\mathbb{R}'\nreads = \"reals\"\ntype = \"field\"\n")
        (self.root / "STRANDS.md").write_text("# Strands\n\n## carrier: finite part\n\n## modes: waves\n\n## Later\n")
        self.write("base", module("base", "accepted", extra='review_waived = "r.md @ 1"'))
        self.write("next", module("next", "accepted", deps=["base"]))
        self.write("early", module("early", "open", "modes"))
        self.write("late", module("late", "draft", "modes", ["base", "early"]))
        self.write("done", module("done", "verified", "modes"))
        self.write("bad", module("bad", "rejected", "modes", ["early"]))
        self.git("init", "-q", "-b", "main")
        self.commit("first")

    def write(self, mid, text, name="module.toml"):
        p = self.root / "modules" / mid / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def git(self, *args):
        # land.sh runs these tests with GIT_INDEX_FILE set, which must not leak into the fixture
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.org", *args],
                       cwd=self.root, env=env, check=True, capture_output=True)

    def commit(self, msg):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", msg)

    def state(self):
        s = dashboard.State(self.root, self.root / "no-quota", self.root / "no-t3.sqlite").compute()
        return s, {m["id"]: m for m in s["modules"] or []}, {x["id"]: x for x in s["strands"]}


class TestData(Case):
    def test_counts_keep_statuses_apart(self):
        _, _, strands = self.state()
        self.assertEqual(list(strands), ["carrier", "modes"])
        c, m = strands["carrier"], strands["modes"]["counts"]
        self.assertEqual((c["counts"]["accepted"], c["counts"]["verified"], c["waived"]), (2, 0, 1))
        self.assertEqual([m[k] for k in ("open", "draft", "accepted", "verified", "rejected")], [1, 1, 0, 1, 1])

    def test_blocked(self):
        _, mods, strands = self.state()
        self.assertEqual(mods["late"]["blocked_by"], [{"id": "early", "status": "open"}])
        self.assertEqual(mods["next"]["blocked_by"], [])
        self.assertEqual([w["id"] for w in mods["next"]["lean_waits"]], ["base"])
        self.assertEqual(mods["bad"]["blocked_by"], [])
        self.assertEqual(strands["modes"]["blocked"], 1)
        self.assertEqual(mods["base"]["used_by"], ["late", "next"])

    def test_broken_files(self):
        for text in ('id = "base"\ntitle = "half', "", 'id = "base"\nstatus = "nearly"\n',
                     'id = "base"\nstatus = "open"\ninput = 3\n'):
            self.write("base", text)
            s, mods, strands = self.state()
            self.assertIn("unreadable", mods["base"])
            self.assertNotIn("status", mods["base"])
            self.assertEqual((mods["base"]["head_status"], mods["base"]["strand"]), ("accepted", "carrier"))
            self.assertEqual(strands["carrier"]["counts"]["unreadable"], 1)
            self.assertEqual(strands["carrier"]["counts"]["accepted"], 1)
            self.assertEqual(mods["next"]["blocked_by"], [{"id": "base", "status": "unreadable"}])
        (self.root / "modules/base/module.toml").write_bytes(b"\xff\xfe")
        self.assertIn("unreadable", self.state()[1]["base"])

    def test_broken_database_is_reported(self):
        (self.root / "db/notation/core.toml").write_text("[[notation]\n")
        s, mods, _ = self.state()
        self.assertEqual(len(mods), 6)
        self.assertIn("core.toml", next(x for x in s["sources"] if x["name"] == "databases")["error"])

    def test_missing_sources_give_no_values(self):
        s, _, _ = self.state()
        self.assertIsNone(s["threads"])
        self.assertTrue(next(x for x in s["sources"] if x["name"] == "T3 threads")["error"])
        self.assertTrue(all(p["checked_at"] is None and not p["windows"] for p in s["quota"]["providers"]))

    def test_history_and_uncommitted(self):
        self.write("early", module("early", "accepted", "modes"))
        self.commit("second")
        self.write("early", module("early", "verified", "modes"))
        self.write("early", "ok", "review-lean.md")
        self.write("late", module("late", "open", "modes") + "broken [")
        s, mods, _ = self.state()
        self.assertEqual([p["counts"]["modes"].get("accepted", 0) for p in s["history"]], [0, 1])
        self.assertEqual((mods["early"]["head_status"], mods["early"]["status"]), ("accepted", "verified"))
        self.assertEqual(sorted(mods["early"]["uncommitted"]), ["module.toml", "review-lean.md"])
        self.commit("a broken file in history")
        self.assertEqual(self.state()[0]["history"][-1]["counts"]["no strand"], {"unreadable": 1})

    def test_branches(self):
        self.git("branch", "idle")
        self.git("checkout", "-q", "-b", "work")
        self.write("new", module("new", "open"))
        self.commit("work")
        self.git("checkout", "-q", "main")
        b = self.state()[0]["branches"]
        self.assertEqual([(x["branch"], x["ahead"], x["files"]) for x in b["active"]],
                         [("work", 1, ["modules/new/module.toml"])])
        self.assertEqual(b["idle"], 1)

    def test_hook_folder_is_not_work(self):
        tree = self.root.parent / "tree"
        self.git("worktree", "add", "-q", "-b", "merged", str(tree))
        for d in (self.root, tree):
            (d / ".claude" / "docs").mkdir(parents=True)
            (d / ".claude" / "docs" / "hook.md").write_text("x")
        s = self.state()[0]
        self.assertEqual((s["branches"]["active"], s["branches"]["idle"], s["other_changes"]), ([], 1, 0))
        (tree / "notes.txt").write_text("x")
        self.assertEqual([(x["branch"], [f["path"] for f in x["uncommitted"]])
                          for x in self.state()[0]["branches"]["active"]], [("merged", ["notes.txt"])])

    def test_no_repo_writes(self):
        snap = lambda: {p: p.stat().st_mtime_ns for p in self.root.rglob("*")}  # noqa: E731
        before = snap()
        self.state()
        self.assertEqual(before, snap())


class TestTex(unittest.TestCase):
    def test_substitution_and_escaping(self):
        t = dashboard.Tex({"n": {"macro": "\\norm", "args": 1, "latex": "\\lVert #1\\rVert"},
                           "r": {"macro": "\\loop", "latex": "\\loop"}})
        self.assertEqual(t.html(r"$\norm{a_1}\le b$"), "‖<i>a</i><sub>1</sub>‖ ≤ <i>b</i>")
        self.assertEqual(t.html(r"$\frac{c}{12}n$"),
                         '<span class="fr"><span><i>c</i></span><span>12</span></span><i>n</i>')
        self.assertEqual(t.html(r"Tr e^{-tD}"), "Tr e<sup>−<i>t</i><i>D</i></sup>")
        self.assertNotIn("<script", t.html(r"<script> $<script>$ \mathrm{<script>} \dref{<script>}"))
        self.assertIn("<code>\\unknown</code>", t.html(r"$\unknown x$"))
        self.assertEqual(t.html(r"\loop<"), r"\loop&lt;")
        for half in (r"$\norm{a", r"\frac{", "$x^", "}{"):
            t.html(half)


class TestRoadmap(Case):
    def setUp(self):
        super().setUp()
        self.road = self.root / "roadmap.toml"
        self.road.write_text(r"""
[[star]]
id = "A1"
statement = '$\RR$'
[[item]]
id = "foundations"
star = "A1"
group = "Inputs"
kind = "definition"
title = '$\RR$'
note = 'Works over $\RR$ & <script>'
coverage = "all"
definitions = ["project", "mathlib"]
truths = ["blessed"]
[[item]]
id = "lemma"
star = "A1"
group = "Results"
kind = "result"
title = "Mixed module statuses"
coverage = "all"
rows = ["L1"]
modules = ["done"]
needs = ["foundations"]
[[item]]
id = "planned"
star = "A1"
group = "Results"
kind = "result"
title = "Planned"
coverage = "all"
planned = ["future"]
[[item]]
id = "uncovered"
star = "A1"
group = "Results"
kind = "result"
title = "No coverage"
coverage = "none"
definitions = ["project"]
[[item]]
id = "started"
star = "A1"
group = "Results"
kind = "result"
title = "Coverage none, one planned module exists"
coverage = "none"
planned = ["done", "future"]
[[item]]
id = "explicit-part"
star = "A1"
group = "Results"
kind = "result"
title = "Some coverage"
coverage = "part"
modules = ["done"]
[[item]]
id = "pending"
star = "A1"
group = "Inputs"
kind = "literature"
title = "Pending inputs"
coverage = "all"
definitions = ["mathlib", "todo"]
truths = ["candidate"]
""")
        for folder, table, column, values in (
            ("definitions", "definition", "lean_status", ("project", "mathlib", "todo")),
            ("truths", "truth", "status", ("blessed", "candidate")),
        ):
            (self.root / "db" / folder / "a.toml").write_text("".join(
                f'[[{table}]]\nid = "{v}"\n{column} = "{v}"\n' for v in values))

    def test_roadmap_resolution(self):
        s, _, _ = self.state()
        self.assertIn("ℝ", s["roadmap"]["stars"][0]["statement_html"])
        items = s["roadmap"]["items"]
        self.assertEqual([(i["id"], i["state"]) for i in items],
                         [("foundations", "done"), ("lemma", "part"), ("planned", "missing"),
                          ("uncovered", "missing"), ("started", "part"), ("explicit-part", "part"),
                          ("pending", "part")])
        started = next(i for i in items if i["id"] == "started")
        self.assertEqual(([m["id"] for m in started["resolved_modules"]], started["planned"]), (["done"], ["future"]))
        self.assertEqual(items[0]["title_html"], "ℝ")
        self.assertIn("ℝ &amp; &lt;script&gt;", items[0]["note_html"])
        self.assertEqual(items[0]["resolved_definitions"],
                         [{"id": "project", "lean_status": "project"}, {"id": "mathlib", "lean_status": "mathlib"}])
        self.assertEqual(items[0]["resolved_truths"], [{"id": "blessed", "status": "blessed"}])
        self.assertEqual(items[1]["modules"], ["done"])
        self.assertEqual([m["id"] for m in items[1]["resolved_modules"]],
                         ["done", "bad", "base", "early", "late", "next"])
        self.assertEqual(items[1]["resolved_modules"][0]["status"], "verified")

    def test_register_counts_and_isolation(self):
        claim = "x" * 170
        register = (f"| A1 | {claim} | — | L1; L2 | reviewed | — |\n"
                    "| L1 | Has modules | — | W4 | reviewed | — |\n"
                    "| L2 | Unreviewed | — | — | source | — |\n"
                    "| L3 | Outside the closure | — | — | reviewed | — |\n"
                    "| W4 | Another series | — | — | reviewed | — |\n")
        with patch.object(dashboard.upstream, "git", side_effect=["abc123\n", register]) as git:
            s, _, _ = self.state()
        git.assert_called_with("show", "abc123:research/README.md")
        r = s["upstream_register"]
        self.assertEqual(r["head"], "abc123")
        self.assertEqual(r["series"][1], {"series": "L", "reviewed": 2, "with_module": 1,
                                          "closures": {"A1": {"rows": 2, "with_module": 1}}})
        self.assertEqual(r["total"], {"reviewed": 4, "with_module": 1,
                                      "closures": {"A1": {"rows": 4, "with_module": 1}}})
        self.assertEqual(r["closures"]["A1"][0],
                         {"label": "A1", "status": "reviewed", "claim": "x" * 160, "depth": 0, "modules": []})
        self.assertEqual(r["closures"]["A1"][-1]["depth"], 2)

        with patch.object(dashboard.upstream, "git", side_effect=FileNotFoundError("upstream")):
            s, _, _ = self.state()
        self.assertIsNone(s["upstream_register"])
        self.assertIsNotNone(s["roadmap"])
        self.assertTrue(next(x for x in s["sources"] if x["name"] == "upstream register")["error"])

        self.road.write_text("[[star]\n")
        with patch.object(dashboard.upstream, "git", side_effect=["abc123\n", register]):
            s, _, _ = self.state()
        self.assertIsNone(s["roadmap"])
        self.assertEqual(s["upstream_register"]["total"]["reviewed"], 4)
        self.assertTrue(next(x for x in s["sources"] if x["name"] == "roadmap")["error"])


class TestServer(Case):
    def setUp(self):
        super().setUp()
        self.write("base", "secret", "other.txt")
        (self.root / "modules/base/prose.tex").symlink_to("/etc/hostname")
        handler = type("H", (dashboard.Handler,), {"state": dashboard.State(self.root, self.root, self.root / "x")})
        self.server = ThreadingHTTPServer(("127.0.0.1", 0), handler)
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        self.addCleanup(self.server.server_close)
        self.addCleanup(self.server.shutdown)

    def get(self, path, host="127.0.0.1"):
        c = HTTPConnection("127.0.0.1", self.server.server_port, timeout=20)
        c.putrequest("GET", path, skip_host=True)
        c.putheader("Host", host)
        c.endheaders()
        r = c.getresponse()
        body = r.read()
        c.close()
        return r.status, body

    def test_served_files(self):
        self.assertEqual(self.get("/file/base/module.toml")[0], 200)
        for path in ("/file/../STRANDS.md", "/file/base/../next/module.toml", "/file/base/..%2f..%2fSTRANDS.md",
                     "/file/..%2f..%2fmodules%2fbase/module.toml", "/file/base/other.txt", "/file/base/prose.tex",
                     "/file/none/module.toml", "/file/base/lean", "/../scripts/db.py", "/dashboard.py",
                     "//etc/passwd", "/file/base/module.toml%00", "/file/base/"):
            self.assertEqual(self.get(path)[0], 404, path)

    def test_foreign_host_is_refused(self):
        self.assertEqual(self.get("/api/state", "localhost:8377")[0], 200)
        self.assertEqual(self.get("/api/state", "evil.example")[0], 403)

    def test_page(self):
        for path in ("/", "/app.js", "/style.css"):
            status, body = self.get(path)
            self.assertEqual(status, 200)
            self.assertNotRegex(body.decode(), r"(?:src|href)=[\"']https?:|@import|url\(")


if __name__ == "__main__":
    unittest.main()
