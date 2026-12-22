# Review 1 of bin-support-of-commuting

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (orchestrator). Date: 2026-12-22.

Verdict: ACCEPT

## Findings

None.

## Checked

I compared the interface, prose and Lamport proof with the database and
`IsBinSupportedOn` in `BinWords.lean`. The argument is the matrix-unit
calculation in the free-field proposal, §2.5. The Lean hypothesis gives a
bounded operator for each off-`A` bin and ordered pair of letters, with the
prescribed `Function.update` action. `Commute O T` is the same equality as
the one written, with its sides exchanged. The conclusion requires one
function of the two restrictions to `A`, giving the matrix coefficient
when the words agree off `A`, with coefficient zero otherwise.

- **<1>1 and <1>2.** Choose the witnesses of the hypothesis. A nonzero
  entry from column `v` to row `w` requires `vᵢ = y` and
  `w = v[i ↦ x]`. Equivalently, `wᵢ = x` and `v = w[i ↦ y]`.
  The identity `⟨T* b_w, b_v⟩ = ⟨b_w, T b_v⟩` uses the adjoint
  on the correct side. The entries are 0 or 1, and the total basis
  determines the claimed vector.
- **<1>3 and <1>4.** For different letters, the diagonal witness for the
  column letter fixes the column and its adjoint kills the row. For a common
  letter `y`, the witness for `(x,y)` sends the original column to the
  updated column, and its adjoint sends the updated row back to the original
  row. Commutation gives the stated zero and the stated invariance,
  respectively, for arbitrary bounded `O`.
- **<1>5 through QED.** At the induction step the next index is off `A`
  and absent from the indices already changed, so the two letters there
  still agree. Applying this to the finite complement of `A` replaces
  the two off-`A` restrictions by those of one fixed word. This defines
  the witness function on all pairs of restrictions. A mismatch off `A`
  uses <1>3, giving the other branch of the Lean conditional.
- **Degenerate cases.** An empty alphabet with a nonempty index set gives
  no words. The constant-zero function witnesses support, even when
  `A` is empty. An empty index set gives exactly one word for any alphabet
  and uses the empty set of updates. A one-letter alphabet likewise has a
  single word. When `A` is empty all diagonal entries agree and off-diagonal
  entries vanish. When `A` is everything the restrictions already specify
  the full words and the off-`A` condition is vacuous.

The review was by hand against the source definitions. Lean elaboration,
compilation and downstream uses were outside this check.
