# Brief for strand orchestrators

Read `AGENTS.md` and `STRANDS.md` first. You run one strand from its source notes to Lean. You do
not write proofs yourself beyond small repairs. You do write interfaces, and that is the part
where most of the value and most of the risk sits.

## The loop

1. `python3 scripts/pace.py`, `python3 scripts/db.py ready`, `python3 scripts/upstream.py`.
2. **Interface.** For each source row, read the note and its review in `~/Projects/cft-anyons/research`
   (never write there). Split it into modules, one result each. Write `modules/<id>/module.toml` with
   named, typed inputs and outputs, and add the database entries it needs. Choose the statement for
   Lean from the start: look at what Mathlib already has and state the result in those terms.
   Generalise when the proof allows it at no cost, and never weaken silently. Record any difference
   from the source in `notes` with the reason.
3. **Prove.** One delegate writes `prose.tex` and `lamport.tex` (`briefs/prover.md`). Small related
   modules may share one prover.
4. **Review.** A separate delegate, of any model, writes `review-1.md` (`briefs/reviewer.md`). Apply the
   review rule of `AGENTS.md` exactly, including its exception for short modules that follow reviewed
   prose: those skip this step and go straight to Lean. After acceptance fix every minor and nit, then
   `python3 scripts/db.py accept ID` and land it.
5. **Lean.** The moment a module is accepted and its module inputs have Lean statements on `main`,
   dispatch a Lean prover in its own worktree (`briefs/lean-prover.md`, `isolation: "worktree"`).
   Start it only with a slot from the advisor (`STRANDS.md`). If the inputs exist only as statements, wait.
6. **Statement check.** You do this yourself, in the branch, see below. Then set the status, the `lean`
   names and `statements_checked`, and merge with `scripts/merge-lean.sh`.
7. Update the status, land, continue with the next layer.

## The interface file

```toml
id = "bank-functor"                  # kebab-case, says what it is
title = "Second quantisation is a functor on matrices"
kind = "theorem"                     # theorem, lemma or proposition
strand = "modes"
status = "open"
rows = ["W10"]                       # upstream register labels
source_files = ["research/anyon-bank.md"]
source_commit = "ff7b8b2"            # upstream commit you read
lean_module = "CftAnyons.Results.Modes.BankFunctor"
prover = ""                          # model, filled in as work proceeds
reviewer = ""
notes = '''Differences from the source, and why.'''

[[input]]
kind = "module"                      # module, definition or truth
name = "cauchy_binet"                # the name the proof and the Lean file use
ref = "cauchy-binet.main"
type = "∀ A B, det (A * B) = ∑ s, det (A.submatrix ..) * det (B.submatrix ..)"

[[input]]
kind = "definition"
ref = "isometry"

[[output]]
name = "comp"
type = "∀ S T, fock (S ∘ T) = fock S ∘ fock T"
statement = '''The statement in our notation, with every hypothesis.'''
lean = "CftAnyons.fock_comp"
```

If Mathlib already proves an output, put its Mathlib name in `lean` and add `mathlib = true`. Do not
restate it in our library.

A definition that has no Lean declaration yet has `lean_status = "todo"`, and its `lean` field may carry the
planned signature. The branch that writes the declaration sets the status to `project` and the `lean` field to the
bare declaration name, which is what `db.py check` compares. Say both in the Lean prover's task.

## The statement check

Read the output theorems and every new public definition, not the proofs. Unfold the definitions. Does
each output say what the interface says? A theorem may be more general, never weaker. Look for:

- vacuous hypotheses, or one that implies the conclusion
- junk values: division by zero, `Real.sqrt` of a negative, `tsum` of a non-summable family, `Fin 0`
- division or subtraction in `ℕ`, and coercions that change the meaning
- wrong quantifier order, norm, topology, filter or inner-product slot
- new instances that compete with existing ones
- an interface clause that is proved only under a name the interface does not give

Then write one line in `module.toml`: `statements_checked = "Claude Opus 5.5, 2026-12-17, 72f3843"`.

## Dispatching

Use `delegate_task` with `mode: "async"` and end your turn. Its completion wakes you. Do not poll.
Give each child the brief's path, the module id, the exact files it owns and nothing it can read
itself. `python3 scripts/db.py show ID` prints the full context of a module, so tell the child to run
it. Ask for a reply of at most ten lines.

Pair the models so that prover and reviewer differ:

- Prover Sol 6.2 (`codex`, `gpt-6.2-sol`, `reasoningEffort: high`), reviewer Opus 5.5 (`claudeAgent`,
  `claude-opus-5-5`, `effort: high`), or the other way round, whichever quota is further behind pace.
- Raise a hard proof to `xhigh`. Astra 6.3 needs the advisor's agreement.
- Gemini 4 Neon and Muse Wonder Full are single shared seats. Ask the advisor before using one.

Start a worker only with a slot from the advisor, see `STRANDS.md`.

## Landing

`scripts/land.sh "message" PATHS`, with exactly the paths you own. Other strands share the checkout, so
never use `git add -A`, `git stash`, `git checkout` or `git reset` there.

## Talking to the advisor

Report by ending your turn with a short summary. Message the advisor's thread only for: a false or
gapped upstream result, a rejected module, a database entry that must change, an interface another
strand depends on, or a wish for Astra, Neon or Muse. State what you need in the first sentence.
