# Review 1 of point-dilation
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **minor**, notes of the interface, "(vi): b^k n_t b^{-k} is n_{t/2^k} after a diffeomorphism that is the identity near 0 ... This neighbourhood of 0 depends on t and not on k": false as worded. The proof shows
   b^k n_t = n_s b^k κ with s = t/2^k, and κ is the identity on a neighbourhood of 0 that does not depend on k. In the form of the notes b^k n_t b^{-k} = n_s κ′ with κ′ = b^k κ b^{-k}, whose neighbourhood of 0 is the image under b^k
   and shrinks like 2^{-k}. The plan (section 2) says the latter correctly. Repair: "(vi): b^k n_t is n_{t/2^k} b^k after a diffeomorphism that is the identity near 0, near a and near d. This neighbourhood of 0 depends on t and not on k."
   The statement, the proof and the remark at the end of lamport.tex are not affected.
2. **nit**, notes, "b ... is x ↦ x/2 on [0, ∞] and near its two ends": true, but step 1.10 states it only up to infinity and to the left of 0. Beyond infinity it is in steps 2.2 and 2.3 of 1.10 (g₂ = f up to w₁ > 1/2), and nothing uses it.
   Repair: "on [0, ∞] and a little to the left of 0".
3. **nit**, notes, "T_t implements a diffeomorphism n_t": only for 0 < t < r. For all other t, T_t = 1. The statement claims nothing there, except (vi) and (vii), which use only 0 < t < r. Repair: add "for 0 < t < r".
4. **nit**, interface: `proper-circle-arc` is declared as an input and cited neither in the statement nor in the proof. Cite it in step 1.1 at (C3), or drop it.
## Checked
**Statement against the Lean type, clause by clause.** No difference found.
- Quantifiers: B, T and r are chosen first, after A, a and d. Then t, k, x, ξ. So one r and one family T serve all k. T is total, and all clauses that need n_t have 0 < t < r. (vi) includes k = 0, where it is trivial.
- (i), (vi): membership in the commutant of a von Neumann algebra is commutation with all its elements. (ii): `mobiusDilate s` is x ↦ eˢx, so −log 2 is x ↦ x/2, and (iv) has the matching direction: BA(L_{2t})B* = A(L_t), hence B*A(L_t)B = A(L_{2t}).
- Arcs: `compl` is the interior of the complement. `(ofIoo a t).compl` is the arc from t through infinity to a, which is R_t. The third arc of (iii) is the complement of (a, ∞), that is (−∞, a). All images of arcs are images of sets of operators, with equality.
- `star B ^ k` is (B*)^k. The proofs of a < 0, d < t and a < t in the arcs are available where they are used.
- Degenerate case: for the trivial net on ℂ all clauses are trivial. For dim H = 1 step 1.21 uses only 2.1, 2.2 and the last line, and step 2.4 is empty. H = 0 is excluded by the unit vacuum.

**The map b.** Re-derived.
- 1.8: 1 + β′ = (1 − s) + s f′ + σ₁′σ₂k + σ₁σ₂′k, and the last two terms are ≥ 0 with the signs of k assumed. The periodic extension fits, since v′ − 1 < u′.
- First use, for f at c = 0: d₀/2 < d₀/4 < 0 < 3/8 < 7/16 < 3/4 < d₀/2 + 1, and f ≥ id on [−1/2, 0], f ≤ id on [0, 1/2]. Right.
- Second use, for f⁻¹ at c = 1/2: f(1/8)/2 < f(1/8) ≤ 1/8 < 1/2 < 1/2 + ρ/4 < 1/2 + ρ/2 < 1. The signs are those of f⁻¹ on [0, 1/2] and on [1/2, 1]. The inverse of the result is f on [1/8, w₁] with w₁ > 1/2. Right.
- Gluing: 1/4 is an inner point of [d₀/4, 3/8] and of [1/8, w₁]. For q, 1/2 + ρ/2 < a₀ + 1 < q < d₀ + 1 < d₀/2 + 1. So the two maps agree near both points. The identity on [a₀ − ε, d₀ + ε] and f on [−ε, 1/2] follow, with d₀ + ε ≤ 3d₀/4 < d₀/2.
- 1.6 and 1.7 are right, also at the end points e and e + 1. The neighbourhood in 1.6 does not depend on t, which 1.11 needs for joint smoothness.

**The family n_t.** β is smooth on ℝ × ℝ, since α vanishes off (−w, w) and w < 1/2. The derivative formula is right, and its numerator is at least π − tM > 0 for 0 ≤ t < r. The points a₀ and d₀ lie in the interior of [w − 1, −w], so n_t is the identity near [a, d] and near infinity.

**(vi).** All bounds on ζ are positive and none contains k. Near 0 both composites are θ((x + t)/2^k); the conditions τ ≥ −ε, |τ| ≤ w/2 and x + t > 0 are the ones needed. From this λ is the identity near 0 and near [a₀, d₀]. λ = λ₋ ∘ λ₊ holds, because λ maps [0, d₀ + 1] to itself.
The moved points lie in the images of [d₀ + ζ, −ζ] and [ζ, a₀ + 1 − ζ]. These are compact subsets of the open arcs L₀ and R₀, so (D2) applies as it is stated, with the closure. The operator identity with W is right, and the phases cancel.
κ need not be the identity at infinity, and this is harmless, since infinity lies in R₀.

**(vii).** Projective continuity is used with n = 1, S = [0, r), and F smooth on all of ℝ × ℝ, which is what the definition asks. t = 0 is in S and n₀ = 1. The choice of the phases by the vacuum and the test vector (ξ + Ω)/√2 give V_t → 1 strongly. The estimate in 1.22 needs V_t → 1 only at ξ and at xξ.

**Inputs.** `map_turn_arc` gets a strictly increasing continuous lift and f(τ) < f(σ) + 1. `compl_turn_arc` gets σ < τ < σ + 1. (D1), (D2), (D3) and clauses (ii), (iii), (iv) of diffeomorphism covariance are each used with their exact hypotheses, and `toCircleNet` has the same algebras.
Every cited entry is declared. Every declared one is cited except the one of finding 4. The statement in lamport.tex is the one of the interface. No literature truth is used, and I found no hidden use of Haag duality, the split property or uniqueness of the vacuum.
The Mathlib-style lemmas of the remark exist in the library. `exists_cutoff_sub` is private, and the remark cites its argument only.

**Numerically**, with explicit bump functions, for (a, d) = (−2, −1), (−30, −0.1), (−0.3, −0.05), (−50, −20), each with t = 0.99r and t = 0.3r and k = 0, 1, 3, 6: φ and F_t are increasing (smallest difference quotients on a grid 0.42 and 0.016),
φ is f on [−ε, 1/2] and the identity on [a₀ − ε, d₀ + ε], and F_s φ^k = φ^k F_t on both intervals of step 1.18 with one ζ for all k. All errors are below 10⁻¹⁵. For (−2, −1), t = 0.99r and k = 1, 3, 6, λ is the identity to the right of 0 up to about 0.11 turns
each time, while κ′ of finding 1 is so only up to 0.055, 0.014 and 0.0018 turns.

**Title and notes.** Apart from findings 1 to 3 they claim no more than is proved. I did not build Lean and did not read the Lean proof in progress.
