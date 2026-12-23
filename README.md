# cft-anyons-formalised

A Lean 4 formalisation of the established results of
[cft-anyons](https://github.com/tobiasosborne/cft-anyons), which turns categorical data into local
lattice models with conformal scaling limits.

Each result is a module with named, typed inputs and outputs. It goes through a prose proof, a
structured proof in Lamport's style, and a Lean proof whose statement is compared with the interface.
A separate agent reviews the structured proof once, except for short proofs that follow a reviewed
source; the interface then says that the review was waived. The [argument DAG](dag.md) shows every
module with its inputs and status. Only modules marked `verified` are proved in Lean.

- [How we work](AGENTS.md)
- [Strands](STRANDS.md), the order of the work
- `db/`, the notation, definitions and external results that every proof must use
- [Lean architecture](lean/ARCHITECTURE.md)

## Progress dashboard

Start it with `systemd-run --user --unit=cftaf-dashboard --working-directory="$PWD" python3 -B scripts/dashboard.py`, then open <http://127.0.0.1:8377>.
Stop it with `systemctl --user stop cftaf-dashboard`. It only reads, and `--host` and `--port` change the address.

North star shows what each theorem needs and which requirements are done, partly covered or missing.
Upstream register shows module coverage by series and lists the dependencies of each north star that still need a module.

## Check

```
python3 scripts/db.py check        # databases, interfaces, references, acceptance locks
scripts/tex.sh                     # typeset all proofs into scratch/tex/all
cd lean && scripts/setup-worktree.sh && scripts/check.sh
```

The Lean scripts assume this machine's shared Mathlib `v4.36.0`. Elsewhere, run `lake exe cache get` and
`lake build` in `lean/`.

## Licence

[AGPL 3.0](LICENSE), as for cft-anyons. Mathlib, which this project depends on, is under Apache 2.0.
