# Review 1 of diffeo-unitaries

Reviewer GPT-6.2 Sol. Prover Claude Opus 5.6. Workspace date 2026-12-22.

Verdict **ACCEPT WITH MINORS**

## Findings

1. **Minor**, ⟨1⟩3. The substitution uses two undeclared Mathlib truths. Declare and cite `mathlib-addcircle-ioc` at period one and `mathlib-change-of-variables-real-line` on `(0,1]`, whose image is `(φ(0),φ(0)+1]`. The nonnegative identity on indicators gives equality of the weighted pushforward measure with circle volume, which also yields the complex integrable identity.
2. **Minor**, ⟨1⟩3–⟨1⟩6 and ⟨1⟩7/⟨2⟩3. The null-set argument applies the measurable formula to the indicator of an arbitrary null set, and the later pointwise notation can read as an equality for the chosen `Lp` coercions. Apply the indicator argument to a measurable null superset and state once that the formulas use measurable representatives and give equalities almost everywhere in `TurnL2`. Pull back exceptional sets using ⟨1⟩3.
3. **Minor**, ⟨1⟩8/⟨2⟩5. The direct citation of `ContinuousMap.toLp_denseRange` has no truth entry. Declare and cite the existing `mathlib-fourier-l2-basis` and `mathlib-addcircle-haar-volume` instead. Finite spans of the continuous characters are dense for Haar probability, which equals volume at period one.

## Checked

- Compared the Lean type with the written statement and the database definitions, using `CircleDiffeo.lean`, `CellArc.lean`, `ProperArc.lean`, and `UltralocalNet.lean` at `t3/ultralocal-merge1` (`f9184db`). The three clauses match the conjugation, support and strong continuity claims. The half-density formula in the interface notes describes the witness constructed in the proof. The existential output gives the three properties used by `ultralocal-implementers`. This is a helper for L94 and the construction agrees with the implementers row in the free-field proposal.
- ⟨1⟩1–⟨1⟩2. The Lean lift is a strictly monotone homeomorphism with both directions smooth. Its derivative is nonnegative by monotonicity and nonzero by differentiating the inverse identity. Equality of turn points means equality modulo an integer. The integer difference of two continuous lifts is constant, and the shift identity makes the derivative periodic. The composition order in the chain rule matches the group multiplication.
- ⟨1⟩3–⟨1⟩5. Re-derived substitution on the one-turn interval and checked that strict positivity of the weight gives nonsingularity for both the map and its inverse. The inverse Jacobian yields the isometry, and the group law supplies a two-sided inverse. In particular `D_{g⁻¹}(τ_g x) D_g(x) = 1` recovers the stated half-density formula. For a rotation by `a` turns the formula sends `f(x)` to `f(x−a)`.
- ⟨1⟩6–⟨1⟩7. The indicator pulls back to membership in the direct image under `g`. The open complementary arc is disjoint from the closure of the moved points, so the inverse fixes it locally and its lift has derivative one there. This uses the open preimage under the turn map even at infinity. For an arc with infinity as an endpoint, that endpoint belongs to neither open complementary arc. The identity has empty moved set and the locality formula holds for every arc.
- ⟨1⟩8 and final QED. Each slice of `F` differs from a genuine lift by a constant integer. Ambient `ContDiffAt` supplies the local first-order regularity needed for continuity of the partial derivative on the parameter subset. The matrix coefficient has the square root of the forward derivative and conjugates the first slot. Compactness of the integration interval gives uniform convergence in the integration variable as the parameter tends to a point of `S`. The unitary norm bound gives uniform approximation of all matrix coefficients by continuous-vector coefficients, and the fixed norm identity gives strong continuity. This also covers a singleton or empty parameter set.

This was a paper review against the Lean and Mathlib sources. Lean elaboration, builds and TeX typesetting were outside the check.
