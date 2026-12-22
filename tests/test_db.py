"""The checker must accept a good module and reject each kind of broken one."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
from db import DB  # noqa: E402

NOTATION = r"""
[[notation]]
id = "norm"
macro = '\norm'
args = 1
latex = '\lVert #1\rVert'
reads = "norm"
type = "V → ℝ"
avoid = ['\\lVert']
"""
DEFS = r"""
[[definition]]
id = "isometry"
term = "isometry"
statement = "x"
lean = "LinearIsometry"
lean_status = "mathlib"
[[definition]]
id = "bank"
term = "bank"
statement = "x"
lean = "CftAnyons.Bank"
lean_status = "project"
"""
TRUTHS = """
[[truth]]
id = "t"
statement = "x"
source = "x"
locator = "x"
status = "candidate"
"""


def module(mid, status="draft", inputs="", extra=""):
    return f'id = "{mid}"\ntitle = "T"\nstatus = "{status}"\n{extra}\n{inputs}\n' \
           '[[output]]\nname = "main"\ntype = "P"\nstatement = "x"\n'


def use(kind, ref, name="h"):
    return f'[[input]]\nkind = "{kind}"\nname = "{name}"\nref = "{ref}"\ntype = "P"\n'


class Check(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        for d, t in (("notation", NOTATION), ("definitions", DEFS), ("truths", TRUTHS)):
            self.write(f"db/{d}/a.toml", t)
        self.lean = "namespace CftAnyons\nstructure Bank where\nend CftAnyons\n"
        self.write("lean/CftAnyons/Defs/Bank.lean", self.lean)
        self.write("modules/a/module.toml", module("a"))
        self.write("modules/b/module.toml", module("b", inputs=use("module", "a.main")))
        self.write("modules/b/lamport.tex", r"\norm{x} by \mref{a.main} % \mathbb")

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, rel, text):
        p = self.root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def errors(self):
        db = DB(self.root)
        db.check(derived=False)
        return "\n".join(db.errors)

    def test_good(self):
        self.assertEqual(self.errors(), "")

    def test_roadmap(self):
        roadmap = """
[[star]]
id = "L94"
[[item]]
id = "prerequisite"
star = "L94"
kind = "definition"
coverage = "all"
definitions = ["bank"]
[[item]]
id = "result"
star = "L94"
kind = "result"
coverage = "part"
needs = ["prerequisite"]
rows = ["UnknownUpstreamRow"]
modules = ["b"]
planned = ["future"]
truths = ["t"]
"""
        self.write("roadmap.toml", roadmap)
        self.assertEqual(self.errors(), "")
        for field, value, want in (
            ('star = "L94"', 'star = "other"', "unknown star"),
            ('kind = "result"', 'kind = "lemma"', "kind must be"),
            ('coverage = "part"', 'coverage = "some"', "coverage must be"),
            ('needs = ["prerequisite"]', 'needs = ["other"]', "unknown item other"),
            ('modules = ["b"]', 'modules = ["other"]', "unknown module other"),
            ('definitions = ["bank"]', 'definitions = ["other"]', "unknown definition other"),
            ('truths = ["t"]', 'truths = ["other"]', "unknown truth other"),
        ):
            with self.subTest(field=field):
                self.write("roadmap.toml", roadmap.replace(field, value))
                errors = self.errors()
                self.assertIn("roadmap.toml: item ", errors)
                self.assertIn(want, errors)
        self.write("roadmap.toml", roadmap.replace('planned = ["future"]', 'planned = ["a"]'))
        self.assertEqual(self.errors(), "")
        self.write("roadmap.toml", roadmap + roadmap)
        self.assertIn("duplicate star id L94", self.errors())
        self.assertIn("duplicate item id result", self.errors())
        self.write("roadmap.toml", "[[star]\n")
        self.assertIn("roadmap.toml:", self.errors())

    def test_text(self):
        for text, want in ((r"\mref{c.main}", "not a declared input"), (r"\dref{isometry}", "not a declared input"),
                           (r"\mathbb{R}", "raw"), (r"\lVert x", "banned spelling"),
                           (r"\newcommand{\x}{y}", "defines a macro")):
            with self.subTest(text):
                self.write("modules/b/lamport.tex", text)
                self.assertIn(want, self.errors())

    def test_references(self):
        for inputs, want in ((use("module", "zz.main"), "unknown module"), (use("module", "a.zz"), "no output"),
                             (use("definition", "zz"), "unknown definition"), (use("truth", "zz"), "unknown truth")):
            with self.subTest(inputs):
                self.write("modules/b/lamport.tex", "")
                self.write("modules/b/module.toml", module("b", inputs=inputs))
                self.assertIn(want, self.errors())

    def test_cycle(self):
        self.write("modules/a/module.toml", module("a", inputs=use("module", "b.main")))
        self.assertIn("cycle", self.errors())

    def test_lean_definitions(self):
        self.write("lean/CftAnyons/Results/X.lean", "noncomputable def rogue : Nat := 0\nprivate def ok := 1\n")
        self.assertIn("rogue is not in db", self.errors())
        self.assertNotIn("ok is not", self.errors())
        self.write("lean/CftAnyons/Defs/Bank.lean", "")
        self.assertIn("CftAnyons.Bank not found", self.errors())

    def test_lean_instances(self):
        self.write("lean/CftAnyons/Defs/X.lean", "noncomputable instance (priority := 100) instRogue : Nat := 0\n")
        self.assertEqual("", self.errors())  # an instance need not be registered
        self.write("lean/CftAnyons/Defs/Bank.lean",
                   "namespace CftAnyons\n@[reducible] instance Bank : Foo Nat where\nend CftAnyons\n")
        self.assertEqual("", self.errors())  # but a definition entry may name one

    def test_acceptance_lock(self):
        self.write("modules/a/lamport.tex", "proof")
        self.write("modules/a/review-1.md", "ACCEPT")
        DB(self.root).accept("a")
        self.assertEqual(self.errors(), "")
        self.assertIn('status = "accepted"', (self.root / "modules/a/module.toml").read_text())
        self.write("modules/a/lamport.tex", "other proof")
        self.assertIn("changed since acceptance", self.errors())

    def test_upstream_review_replaces_ours(self):
        self.write("modules/a/module.toml", module("a", extra='upstream_review = "research/reviews/a.md @ abc"'))
        self.write("modules/a/lamport.tex", "proof")
        DB(self.root).accept("a")
        self.assertEqual(self.errors(), "")

    def test_verified_needs_statement_check(self):
        for extra, ok in (("", False), ('statements_checked = "me, today, abc"\n', True)):
            self.write("modules/a/module.toml", module("a", "verified", extra=extra))
            missing = "statements_checked" in self.errors()
            self.assertEqual(missing, not ok)

    def test_review_waiver(self):
        waive = 'review_waived = "research/reviews/a.md @ abc"\n'
        self.write("modules/a/module.toml", module("a", extra=waive + 'rows = ["A1"]'))
        self.write("modules/a/lamport.tex", r"\step{1}{1} x")
        DB(self.root).accept("a")
        self.assertEqual(self.errors(), "")
        self.write("modules/a/lamport.tex", r"\step{1}{1} x" * 21)
        self.assertIn("at most 20", self.errors())
        self.write("modules/a/module.toml", module("a", inputs=use("truth", "t"), extra=waive))
        self.assertIn("without an upstream row", self.errors())
        self.assertIn("uses a literature truth", self.errors())

    def test_review_waived_by_brief(self):
        self.write("briefs/x.md", "`b` is mentioned.\n   Review waived: `a`.\n")
        for mid in "ab":
            self.write(f"modules/{mid}/module.toml", module(mid, extra='review_waived = "briefs/x.md ruling 2"\n'))
        errors = self.errors()
        self.assertNotIn("a: review_waived", errors)
        self.assertIn("b: review_waived without an upstream row", errors)

    def test_mathlib_truth_needs_signature(self):
        self.write("db/truths/a.toml", TRUTHS.replace("candidate", "blessed").replace(
            'source = "x"', 'source = "Mathlib v4"\nlean = "Foo.bar, Foo.baz"') + 'checked_by = "x"\n')
        self.write("db/truths/mathlib-signatures.txt", "## Foo.bar\n@Foo.bar : True\n")
        self.assertNotIn("no signature for Foo.bar", self.errors())
        self.assertIn("no signature for Foo.baz", self.errors())

    def test_accepted_needs_accepted_inputs_and_blessed_truths(self):
        self.write("modules/b/module.toml", module("b", "accepted", use("module", "a.main") + use("truth", "t", "k")))
        e = self.errors()
        self.assertIn("its input a is draft", e)
        self.assertIn("not blessed", e)
        self.assertIn("without a review", e)

    def test_lean_imports(self):
        self.write("modules/a/module.toml", module("a", extra='lean_module = "CftAnyons.Results.A"'))
        self.write("modules/b/module.toml", module("b", extra='lean_module = "CftAnyons.Results.B"'))
        self.write("modules/b/lamport.tex", "")
        self.write("lean/CftAnyons/Results/B.lean", "import CftAnyons.Results.A\n")
        self.assertIn("not a declared input", self.errors())

    def test_rules_file(self):
        self.write("modules/a/module.toml", module("a", extra='lean_module = "CftAnyons.Results.A"'))
        self.write("modules/b/module.toml", module("b", extra='lean_module = "CftAnyons.Results.B"'))
        self.write("modules/b/lamport.tex", "")
        self.write("lean/CftAnyons/Results/BankRules.lean", "public import CftAnyons.Results.A\n")
        self.write("lean/CftAnyons/Results/B.lean", "import CftAnyons.Results.BankRules\n")
        e = self.errors()
        self.assertIn("belongs to no module", e)
        self.assertIn("b: Lean file imports a, not a declared input", e)
        self.write("db/definitions/a.toml", DEFS + 'rules = "CftAnyons.Results.BankRules"\n')
        self.assertNotIn("belongs to no module", self.errors())

    def test_part_files(self):
        self.write("modules/a/module.toml", module("a", extra='lean_module = "CftAnyons.Results.A"'))
        self.write("modules/b/module.toml", module("b", extra='lean_module = "CftAnyons.Results.B"'))
        self.write("modules/b/lamport.tex", "")
        self.write("lean/CftAnyons/Results/A.lean", "import CftAnyons.Results.A.Blocks\n")
        self.write("lean/CftAnyons/Results/A/Blocks.lean", "")
        self.assertEqual(self.errors(), "")
        self.write("lean/CftAnyons/Results/B.lean", "import CftAnyons.Results.A.Blocks\n")
        self.assertIn("CftAnyons.Results.B: imports CftAnyons.Results.A.Blocks, a part of another module",
                      self.errors())
        self.write("lean/CftAnyons/Results/B.lean", "")
        self.write("lean/CftAnyons/Results/C/Blocks.lean", "")
        self.assertIn("CftAnyons.Results.C.Blocks: belongs to no module", self.errors())

    def test_mathlib_output_needs_no_restatement(self):
        head = 'lean_module = "CftAnyons.Results.A"'
        self.write("lean/CftAnyons/Results/A.lean", "")
        self.write("modules/a/module.toml", module("a", "lean", extra=head) + 'lean = "Foo.bar"\n')
        self.assertIn("no Lean declaration", self.errors())
        self.write("modules/a/module.toml", module("a", "lean", extra=head) + 'lean = "Foo.bar"\nmathlib = true\n')
        self.assertNotIn("no Lean declaration", self.errors())

    def test_output_in_a_part(self):
        head = 'lean_module = "CftAnyons.Results.A"'
        self.write("lean/CftAnyons/Results/A.lean", "public import CftAnyons.Results.A.Blocks\n")
        self.write("lean/CftAnyons/Results/A/Blocks.lean", "")
        self.write("modules/a/module.toml", module("a", "lean", extra=head) + 'lean = "Foo.bar"\n')
        self.assertIn("no Lean declaration", self.errors())
        self.write("lean/CftAnyons/Results/A/Blocks.lean", "theorem Foo.bar : True := trivial\n")
        self.assertNotIn("no Lean declaration", self.errors())


if __name__ == "__main__":
    unittest.main()
