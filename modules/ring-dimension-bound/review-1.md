# Review 1 of ring-dimension-bound

Reviewer: GPT-6.2 Sol (high). Prover: GPT-6.2 Sol (high). Date: 2026-12-21.

Verdict: ACCEPT

## Findings

1. **minor**, step ⟨1⟩4. The finrank lemmas are unlisted. Use the injection already proved to send a source basis to a linearly independent family. A basis of the target product is given by the component bases embedded in their respective coordinates, so the cardinality of that family is bounded by the sum of the component dimensions.

## Checked

- The typed statement supplies the exponential estimate used in L41 and includes the case `M = 0). The simple unit then has a representative in the finite family, so the resolution has one index and the dimension is the corresponding `d_i ≤ c`. In finite-dimensional graded Hilbert spaces, two copies of the unit in `X` already give dimension two at this power.
- The finite-linear parent supplies simple representatives and finite-dimensional Hom spaces. Invert the representative isomorphism furnished in the opposite direction when forming the inclusion. The verified `orthogonal-decomposition.decomposition` at each `Y ⊗ S_i` supplies the resolution. The inverse followed by the forward isomorphism cancels in `b_ij ≫ a_ij`. Left whiskering is additive and functorial under the monoidal preadditive structure and agrees with the left-factor successor in `tensorPow`. Summing the composites first over the inner indices and then over the outer indices gives the successor identity. Counting one row per outer index gives at most `(card A) * c` pairs, the cardinality bound at the successor.
- Postcomposition with the projections is linear and has a left inverse given by composing each coordinate with its inclusion and summing. The product has finite-dimensional components over `ℂ`, so the cited finrank lemmas have the required finiteness and freeness hypotheses. The resulting bound is `(card A) * c ≤ c^(M+1)`. The empty resolution also gives the zero Hom space. I checked the count and inequality for powers zero through nine in the two-class graded example with `Y` of multiplicities `(2, 1)` and `X` of multiplicities `(2, 3)`, and also with `Y = 0`.

## Proposed database entries

- If citing the finrank lemmas directly, the pinned Mathlib statements are `LinearMap.finrank_le_finrank_of_injective` in `Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean:540` and `Module.finrank_pi_fintype` in `Mathlib/LinearAlgebra/Dimension/Constructions.lean:294`. The former bounds source finrank for an injective linear map with finite target. The latter computes the finrank of a product indexed by a finite type with free finite components.
