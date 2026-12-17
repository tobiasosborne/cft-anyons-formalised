# Lean review of fock-minors

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/formalize-exterior-power-lemmas`. Reviewed commit: `f5a7cc5`.

Verdict: PASS

## Semantics

- `comp` — Mathlib's `exteriorPower.map_comp` applies the exterior power of the first map before that of the second, in every degree. Agrees.
- `id` — Mathlib's `exteriorPower.map_id` gives the identity of the exterior power in every degree. Agrees.
- `minor` — Entry `T, J` is the coefficient of the target wedge indexed by `T` in the image of the source wedge indexed by `J`. The determinant uses rows from `T` and columns from `J`, both in increasing order. The empty determinant is one. Agrees.
- `minor_one` — The determinant of the identity minor is one on equal row and column subsets and zero otherwise. The equal-subset case includes degree zero. Agrees.
- `cauchy_binet` — The sum runs over the intermediate subsets of size `p`, with entries from the left factor followed by entries from the right. When there are no intermediate subsets the sum is zero. Agrees.
- `minor_block` — `Fin.castAdd` takes the preimages for `T₁, J₁` in the initial blocks and `Fin.natAdd` takes those for `T₂, J₂` in the final blocks. All four keep the inherited order. When the initial cardinalities agree, the final cardinalities agree because both totals are `p`. The result is a product of the two minors, with an empty minor contributing one. At degree zero both minors are empty. When the initial cardinalities differ, either the initial row part or the final row part has more rows than columns available in its block, and every determinant term vanishes. This includes rectangular blocks with a zero dimension. Agrees.

## Refactored

- Made the two cardinality sums explicit in the dependent branch before deriving the equality for the final blocks.

## Left as is, with the reason

- The dependent conditional supplies precisely the cardinality equality needed to construct the two square block minors. The proof uses a common row and column reindexing in the equal case, so the determinant needs no sign.
