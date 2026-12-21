"""Read dependency labels and depths from a synthetic upstream register."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import upstream  # noqa: E402


class TestRegister(unittest.TestCase):
    def test_closure(self):
        register = upstream.rows("""
| Label | Claim | Scope and assumptions | Depends on | Status | Study and review |
|---|---|---|---|---|---|
| L1 | $|a|$ | — | A2′ §3, PR12a; W1 (extra); see L8, L9, PR12ab | reviewed | — |
| A2′ | First | — | W1, L1 | reviewed | — |
| PR12a | Second | — | L2; A3' | source | — |
| A3' | Third | — | | reviewed | — |
| W1 | Fourth | — | L2 | reviewed | — |
| L2 | Fifth | — | | reviewed | — |
| L8 | Unrelated | — | | reviewed | — |
""")
        self.assertEqual(register["L1"][1], "$|a|$")
        self.assertEqual(list(upstream.deps(register, "L1")), ["A2′", "PR12a", "W1"])
        self.assertEqual(list(upstream.deps(register, "PR12a")), ["L2", "A3'"])
        self.assertEqual(upstream.closure(register, "L1"), {"L1": 0, "A2′": 1, "PR12a": 1,
                                                             "W1": 1, "L2": 2, "A3'": 2})
        with self.assertRaises(KeyError):
            upstream.closure(register, "L9")
