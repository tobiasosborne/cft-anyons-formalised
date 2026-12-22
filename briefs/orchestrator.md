# Brief for strand orchestrators

Read `AGENTS.md` and `STRANDS.md` first. You run one tranche, named in your task, from its source notes to Lean.
The north star is L94 (`AGENTS.md`). `briefs/l94.md` is the plan of that line with the advisor's rulings, and
`roadmap.toml` lists what it needs; only the advisor edits those two. You do
not write proofs yourself beyond small repairs. You do write interfaces, and that is the part
where most of the value and most of the risk sits.

## The loop

1. `python3 scripts/pace.py`, `python3 scripts/db.py ready`, `python3 scripts/upstream.py`.
   `pace.py` reads a cache that T3 refreshes every few minutes while threads run, and prints its age. The live tool
   `~/.claude/skills/quota/scripts/quota.sh` is rate-limited when several agents call it, so use it only when the
   cache is over an hour old. The figures are whole percents, so a gap under half a point says nothing.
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
   If the inputs exist only as statements, wait.
6. **Statement check.** You do this yourself, see below. Then merge:
   `CHECKER="Claude Opus 5.6" scripts/regmerge.sh BRANCH SHA "LEAN BY" MODULE...` brings the branch up to main
   (`scripts/premerge.sh`) and builds it in its worktree before it asks for the landing lock. Under the lock it takes what landed
   meanwhile, marks the modules verified with `statements_checked`, runs the full Lean gate in the worktree (`scripts/merge-lean.sh`),
   merges only if the gate passed on exactly the merged tree, and lands. Nobody may work in the worktree while this runs. Other orchestrators
   merge too, so yours may wait: run it in the background with a timeout of thirty minutes, send the output to
   a log file and look for "CHECK PASSED". Land your own database and module files before you merge: a merge
   does not apply over an unlanded edit to a file the branch also changes. Put several small modules of one
   Lean worker on one branch, so that one gate covers them.
7. Update the status, land, continue with the next layer. Once a merged worktree will not be reused by a
   continuing worker, remove it (delete `.claude/` inside it if that is the only untracked directory, then run
   `git worktree remove PATH` without `--force`, and `git branch -d BRANCH`) so old build trees do not fill the disk.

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

First `python3 scripts/stcheck.py BRANCH MODULE`: it compares each theorem signature on the branch with the
interface type and prints EQUAL or DIFFER. Then read the output theorems and every new public definition, not the
proofs. Unfold the definitions. Does
each output say what the interface says? A theorem may be more general, never weaker. Look for:

- vacuous hypotheses, or one that implies the conclusion
- junk values: division by zero, `Real.sqrt` of a negative, `tsum` of a non-summable family, `Fin 0`
- division or subtraction in `ℕ`, and coercions that change the meaning
- wrong quantifier order, norm, topology, filter or inner-product slot
- new instances that compete with existing ones
- an interface clause that is proved only under a name the interface does not give

Then write one line in `module.toml`: `statements_checked = "Claude Opus 5.6, 2026-12-22, 72f3843"`.

## Dispatching

Use `delegate_task` with `mode: "async"` and end your turn. Its completion wakes you. Do not poll.
Give each child the brief's path, the module id, the exact files it owns and nothing it can read
itself. `python3 scripts/db.py show ID` prints the full context of a module, so tell the child to run
it. Ask for a reply of at most ten lines.

Models, see the quota rule in `STRANDS.md`:

- Provers, Lean provers and reviewers are Claude Opus 5.6 (`providerInstanceId: "claudeAgent"`,
  `model: "claude-opus-5-6"`, `options: {"effort": "high"}`, or `"xhigh"` for a hard proof). Never lower.
- A reviewer may also be GPT-6.2 Sol (`providerInstanceId: "codex"`, `model: "gpt-6.2-sol"`,
  `options: {"reasoningEffort": "high"}`), where a view from another model is worth it: a new shared definition, a
  statement that carries much weight, a long argument that is not in the source. Opus may review Opus. Sol only reviews.

Your task names your worker slots. Never have more workers running than that. A Lean worker gets
`isolation: "worktree"`, which is created from the current commit of main, so land first. Tell every Lean
worker: `cd lean` first, then `scripts/lake.sh …`, never `--dir`.

Lean calls run in three pools (`lean/scripts/lake.sh`): workers share ten slots, your own short elaborations with
`CFTAF_ORCH=1` share three, and the merge gate has a slot of its own under the landing lock. Use `CFTAF_ORCH=1`
only for single files, never for a build. A worktree created before 2026-12-21 10:20 still has the old scripts, in
which every `check.sh` queues for one slot: in such a worktree run
`git checkout main -- lean/scripts/lake.sh lean/scripts/check.sh` before the gate, or merge main. A cold full build
in a fresh worktree takes half an hour at two threads. `lean/scripts/setup-worktree.sh` copies the compiled files of
the main checkout, so run it first in every new worktree; after it the first build takes seconds.

Before a proof of a new interface is commissioned, check that the output types elaborate: write them with
`:= by sorry` into a file under `scratch/` and run `cd lean && CFTAF_ORCH=1 scripts/lake.sh env lean ../scratch/FILE`.
Untracked proof files in `modules/` enter the generated `tex/all.tex`, so land a finished proof as `draft`
before you land or merge anything else.

## Landing

`scripts/land.sh "message" PATHS`, with exactly the paths you own. Other strands share the checkout, so
never use `git add -A`, `git stash`, `git checkout` or `git reset` there. The command waits while a merge of
another orchestrator holds the lock, so give it a timeout of ten minutes.

Several orchestrators write database entries at the same time. Your task names your own files under
`db/definitions/`, `db/notation/` and `db/truths/`; put new entries only there, because a landing commits a
whole file. `db/truths/mathlib-signatures.txt` is generated and shared: land it together with your truths file.
`python3 scripts/db.py check` reads the whole working tree, so an error in a file of another tranche is theirs
to fix; `land.sh` checks only what it commits.

## Talking to the advisor

Report by ending your turn with a short summary. Message the advisor's thread only for: a false or
gapped upstream result, a rejected module, a database entry that must change, or an interface another
strand depends on. State what you need in the first sentence.
