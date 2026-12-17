# Brief for the one Lean review

You get a branch and a module id. Read the interface and the statement in `lamport.tex` before the Lean
file. You own `modules/ID/review-lean.md`, and you may refactor the Lean files of the module on the branch.

**Semantics.** Unfold every definition in the output theorems. Does each one say exactly what the
interface says? Look for vacuous hypotheses, a hypothesis that implies the conclusion, junk values
(division by zero, `Real.sqrt` of a negative, `tsum` of a non-summable family, `Fin 0`), coercions that
change meaning, a wrong quantifier order, the wrong norm, topology or inner-product slot, natural
subtraction, missing edge cases, and definitions that differ from the database. Instantiate the theorem on
a small example when in doubt. A semantic difference is the only ground for REJECT.

**Quality.** Fix these directly, keeping the build green: instance diamonds and duplicate instances, a
type synonym leaking instances, definitions Mathlib already has, `def` where `abbrev` or a `structure` is
right, `@[simp]` lemmas that are not in normal form or loop, defeq abuse, `erw`, non-terminal `simp`,
`change` papering over a missing lemma, overly specific types, unused hypotheses, unbundled data that
should be bundled, long proofs that split into lemmas, wrong names, missing docstrings, wide imports.

```
# Lean review of ID
Reviewer: model. Prover: model. Date. Branch and commit.
Verdict: PASS | REJECT
## Semantics
One line per output: what the Lean statement says in words, and whether it agrees.
## Refactored
## Left as is, with the reason
```

Finish with `lean/scripts/check.sh`, commit on the branch, and reply with the verdict in at most five lines.
