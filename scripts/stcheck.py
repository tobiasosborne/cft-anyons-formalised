#!/usr/bin/env python3
"""Statement check, first pass: compare each Lean theorem signature on a branch with the interface type.

    python3 scripts/stcheck.py BRANCH MODULE

Run it in the main checkout. It prints EQUAL or DIFFER for every output, and the lines of the Lean file that
deserve a look (definitions, instances, options, imports). EQUAL means equal up to whitespace. It does not
replace reading the statements and the new definitions, see briefs/orchestrator.md.
"""
import re, subprocess, sys, tomllib
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
branch, mid = sys.argv[1:3]
W = Path([l.split()[0] for l in subprocess.run(["git", "-C", str(ROOT), "worktree", "list"], capture_output=True, text=True).stdout.splitlines() if l.endswith(f"[{branch}]")][0])
print("worktree", W, "| head", subprocess.run(["git", "-C", str(W), "log", "--oneline", "-1"], capture_output=True, text=True).stdout.strip())
print(subprocess.run(["git", "-C", str(ROOT), "diff", "--stat", f"main...{branch}"], capture_output=True, text=True).stdout.strip())
m = tomllib.loads((W/f"modules/{mid}/module.toml").read_text()); m0 = tomllib.loads((ROOT/f"modules/{mid}/module.toml").read_text())
assert m["output"] == m0["output"], "interface differs on branch"
F = W/"lean"/(m["lean_module"].replace(".", "/") + ".lean"); t = F.read_text()
print(F.name, len(t.splitlines()), "lines")
for l in t.splitlines():
    if re.search(r"sorry|axiom|native_decide|maxHeartbeats|set_option|^def |^abbrev |^structure |^class |^inductive |instance|^public import|^import|^variable|^noncomputable|^notation|^open", l): print("   ", l[:160])
norm = lambda s: re.sub(r"\s+", " ", s).strip().replace("Module.finrank", "finrank")
for o in m["output"]:
    leaf = o["lean"].split(".")[-1]
    mm = re.search(r"^(?:private |protected )?theorem (?:[A-Za-z0-9_.]+\.)?%s(?![A-Za-z0-9_.'])" % re.escape(leaf), t, flags=re.M)
    if not mm: print("NOT FOUND", leaf); continue
    i = mm.start(); j = t.rfind("/--", 0, i)
    ks = [x for x in (t.find(":= by", i), t.find(":=\n", i)) if x > 0]
    sig = norm(t[mm.end():min(ks)]); it = norm(o["type"])
    tag = f"module: {mid}.{o['name']}" in t[j:i]
    if sig == it: print(f"EQUAL   {o['name']} tag={tag}")
    else:
        k = 0
        while k < min(len(sig), len(it)) and sig[-1 - k] == it[-1 - k]: k += 1
        print(f"DIFFER  {o['name']} tag={tag}\n   iface-only prefix: {it[:len(it) - k]}\n   lean-only prefix:  {sig[:len(sig) - k]}")
