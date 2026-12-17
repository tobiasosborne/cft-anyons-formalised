#!/usr/bin/env python3
"""Record the elaborated signature of every Mathlib declaration that db/truths/ names.

    python3 scripts/signatures.py      # rewrites db/truths/mathlib-signatures.txt

A theorem line in the Mathlib source omits the section variables, so hypotheses get lost when it is
copied. `#check @name` prints all of them. `db.py check` refuses a blessed Mathlib truth without a
recorded signature, and `db.py show` prints the signature below our wording.
"""
import re
import subprocess
import sys

from db import DB, ROOT, SIGNATURES, truth_names


def main():
    names = sorted({n for t in DB().truths.values() for n in truth_names(t)})
    scratch = ROOT / "lean" / "scratch"
    scratch.mkdir(exist_ok=True)
    src = scratch / "Signatures.lean"
    src.write_text("import Mathlib\nset_option format.width 100000\n" +
                   "".join(f'#eval IO.println "## {n}"\n#check @{n}\n' for n in names))
    run = subprocess.run(["scripts/lake.sh", "env", "lean", str(src)], cwd=ROOT / "lean",
                         capture_output=True, text=True)
    text = re.sub(r"^\S*Signatures\.lean:\d+:\d+: ", "", run.stdout, flags=re.M)
    text = re.sub(r"^info: ", "", text, flags=re.M)
    bad = [line for line in text.splitlines() if line.startswith("error")]
    if run.returncode or bad:
        sys.exit("\n".join(bad) or run.stderr)
    (ROOT / SIGNATURES).write_text(text)
    print(f"{len(names)} signatures")


if __name__ == "__main__":
    main()
