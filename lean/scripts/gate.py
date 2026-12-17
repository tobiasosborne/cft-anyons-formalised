#!/usr/bin/env python3
"""Helpers of check.sh: scan for forbidden constructs, and list and check axioms.

    gate.py scan            forbidden constructs under CftAnyons/
    gate.py axioms-file     a Lean file printing the axioms of every named module output
    gate.py axioms-check F  check the output of that file
"""
import re
import sys
import tomllib
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent
LICENSE_LINE = "Released under AGPL 3.0 license as described in the file LICENSE."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
BANNED = [r"^\s*(?:private |protected )?axiom\b", r"\bnative_decide\b", r"\bunsafe\b", r"\bimplemented_by\b",
          r"@\[extern", r"\bsorry\b", r"\badmit\b", r"\bskipKernelTC\b", r"ofReduceBool"]


def scan():
    bad = 0
    for p in sorted([*LEAN.glob("CftAnyons/**/*.lean"), LEAN / "CftAnyons.lean"]):
        text = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), p.read_text(), flags=re.S)
        raw = p.read_text().splitlines()
        for n, line in enumerate(text.splitlines(), 1):
            code = line.split("--")[0]
            for pat in BANNED:
                if re.search(pat, code):
                    print(f"FORBIDDEN {p.relative_to(LEAN)}:{n}: {line.strip()}")
                    bad = 1
            if "maxHeartbeats" in code and "-- heartbeats:" not in (raw[n - 2] if n > 1 else ""):
                print(f"UNJUSTIFIED maxHeartbeats {p.relative_to(LEAN)}:{n}")
                bad = 1
    root = (LEAN / "CftAnyons.lean").read_text()
    for p in sorted(LEAN.glob("CftAnyons/**/*.lean")):
        if p.read_text().splitlines()[2:3] != [LICENSE_LINE]:
            print(f"LICENCE LINE {p.relative_to(LEAN)}:3: expected '{LICENSE_LINE}'")
            bad = 1
        mod = ".".join(p.relative_to(LEAN).with_suffix("").parts)
        if not re.search(r"^(?:public )?import %s$" % re.escape(mod), root, flags=re.M):
            print(f"NOT IMPORTED by CftAnyons.lean: {mod}")
            bad = 1
    return bad


def outputs():
    for p in sorted((LEAN.parent / "modules").glob("*/module.toml")):
        m = tomllib.loads(p.read_text())
        if m["status"] in ("lean", "verified"):
            yield from (o["lean"] for o in m["output"] if o.get("lean"))


def main(argv):
    if argv[1] == "scan":
        return scan()
    if argv[1] == "axioms-file":
        print("import CftAnyons")
        for o in outputs():
            print(f"#print axioms {o}")
        return 0
    text, bad = Path(argv[2]).read_text(), 0
    for o in outputs():
        m = re.search(r"'%s' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])" % re.escape(o), text)
        if not m:
            print(f"AXIOMS: no report for {o}")
            bad = 1
        elif extra := {a.strip() for a in (m[2] or "").split(",") if a.strip()} - STANDARD:
            print(f"AXIOMS: {o} uses {sorted(extra)}")
            bad = 1
    print(f"axioms: {len(list(outputs()))} outputs checked")
    return bad


if __name__ == "__main__":
    sys.exit(main(sys.argv))
