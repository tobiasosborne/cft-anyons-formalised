# Brief for Lean provers

Read `lean/ARCHITECTURE.md`, then `python3 scripts/db.py show ID`, then `modules/ID/lamport.tex`. You work in
your own worktree on its branch. Run `lean/scripts/setup-worktree.sh` once, and build only with
`lean/scripts/lake.sh`. Call it from inside `lean/` (`cd lean`, then `scripts/lake.sh build …`), never with
`--dir`: from another directory elan takes a different Lean, which rebuilds the shared packages.

You own the Lean file the interface names, new files under `lean/CftAnyons/ForMathlib/`, their lines in
`lean/CftAnyons.lean`, and the definitions your task names under `lean/CftAnyons/Defs/`.

- Search Mathlib before you define or prove anything general. Prefer its structures and generality.
- The output theorems carry the names and the meaning the interface gives. If a statement needs an extra
  hypothesis, is false, or is awkward as stated, stop and report. Do not change it yourself.
- Follow the Lamport steps where they help. A shorter Mathlib route is welcome.
- No `sorry`, `axiom`, `native_decide` or unexplained `maxHeartbeats`. A literature truth enters as an
  explicit hypothesis of the theorem.
- Delete only files you created yourself. Another session's scratch directory is not yours, even in your worktree.
- Never use `pkill` or `killall`: other workers build files of the same name. Stop a process of your own by its number.
- Mathlib style: naming, docstrings on every public declaration, a module docstring, narrow imports,
  short proofs, `private` or `ForMathlib` for helpers. The linters stay silent.
- Nobody polishes the code after you. Before you finish, look for instance diamonds, duplicate instances,
  definitions Mathlib already has, unused hypotheses and proofs that should split into lemmas.

Finish with `lean/scripts/check.sh`, then commit on your branch. Reply in at most ten lines: branch,
commit, the final statements, anything in the informal proof that was wrong or missing, and what would
belong in Mathlib.
