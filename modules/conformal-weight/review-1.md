# Review 1 of conformal-weight
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

The three statements are true and every step holds. No blocker, major or minor.

## Findings
1. **nit**, input `eigenvector`: it is declared, but only remark (a) cites it. Either cite it in ⟨1⟩17 or drop the input. It gives a shorter ⟨1⟩17: with
   y = e^{-E_i} > 0 and t = 2πx it says Ug_t b_i = e^{itE_i}b_i = V_x b_i. Both operators are bounded, so they agree on the closure of the span of the b_i.
2. **nit**, remark (d): `exists_hilbertBasis_of_periodic_unitary` needs an invariant unit vector. That is a vector of weight h, so it can be used only after
   ⟨1⟩8 and does not replace ⟨1⟩6 in the proof of `exists`. `PeriodicFourierUniqueness` is stated for period 2π, so f has to be rescaled. The same fact for
   the circle of any length T is `eq_zero_of_fourierCoeff_eq_zero` in `PeriodicUnitaryEigenbasis`.

## Checked
**Statements.** The types of `exists`, `turn` and `heat` were compared by script with `exists_conformalWeight`, `rot_one` and `exists_heat` in
`scratch/law/G11/Statements.lean`: the same tokens, up to the place of the binders of H and K. The texts in the interface and in `lamport.tex` are identical
and agree with the types.

**Full turn, ⟨1⟩2.** Rot(2π) is the class of −1, the unit of the Möbius group. So V_1 commutes with all π_I(a), and it is a scalar of modulus one.

**Weight spaces, ⟨1⟩4 to ⟨1⟩7.** F(x) = e^{-2πi(s+n)x}V_xξ has period one because V_1 = e^{2πis}, and V_yF(x) = e^{2πi(s+n)y}F(x+y), so z_n(ξ) ∈ K_{s+n}.
The coefficients of f are ⟨η, z_n(η)⟩ = 0. The estimate in ⟨2⟩4 was redone: at least ½·δ·cos(πδ/2)^{2N} on |x| ≤ δ/2, at least 0 up to δ, at least
−cos(πδ)^{2N} on the rest. For 0 < δ < ½ the quotient of the cosines is greater than 1, a contradiction. So the span is dense, and since K ≠ 0 at least one
K_a is not zero.

**Least weight, ⟨1⟩8 and ⟨1⟩9.** The scalar fixes the weights only modulo one: S ⊆ s + ℤ. Positive energy, K_a = 0 for a < 0, bounds S from below by 0. A
nonempty set of integers that is bounded below has a least element, so h exists and h ≥ 0. The other weights are h + n with n ∈ ℕ.

**Heat, ⟨1⟩10 to ⟨1⟩16.** The sum over the basis is Σ_a d(a)e^{-ta}, as in `cover-trace-class-heat`. The eigenvalues e^{-E_i} lie in (0, 1], which gives
0 ≤ X ≤ 1 and injectivity. X^t b_i = e^{-tE_i}b_i, and Cauchy–Schwarz with Bessel gives the bound of the extended trace norm for every t > 0.

**Fields, ⟨1⟩18.** Compared one by one with `covariant-sector` and with the structure in `lean/CftAnyons/Defs/CovariantSector.lean`: nontrivial, family,
localisable, irreducible, map_add, continuous, turn (e^{2πih}, from `turn`), covariant (Rot(2πx), with R(x) = U(Rot(2πx))), nonneg, le_one, injective, trace
norm of X^t for all t > 0, commutation. All are proved, and nothing else is asked.

**Sign and 2π, ⟨1⟩17.** On ξ ∈ K_a: Xξ = e^{-a}ξ and g_t(y)/y = e^{-it log y} = e^{ita} at y = e^{-a}. V_xξ = e^{2πiax}ξ, so t = 2πx with the plus sign.
Also checked numerically for a = 0, 1/16, 1/2, 1.4, 3.5 and six values of x (`scratch/conformal-weight-review/num.py`), with the action
of the rotation matrices on v(t).

**Uniqueness, ⟨1⟩19.** The first property fixes X on the dense span of the K_a, and X is bounded.

**Degenerate cases.** dim K_h > 1: no step uses that the lowest weight is simple. h = 0: X then has the eigenvalue 1, which 0 ≤ X ≤ 1 allows, and
`covariant-sector` has no condition on the fixed vectors of X, unlike `net-dynamics`. The case dim K = 1 with V trivial gives X = 1 and h = 0, consistent.
