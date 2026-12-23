# G14. Haag duality of Möbius covariant nets: plan

Orchestrator *index*, Claude Opus 5.6, 2026-12-23. A plan with a proof on paper. Nothing here is reviewed or verified.
Approved by the advisor on 2026-12-23. *site* does `positive-translations`, `mobius-generators` and `standard-net-duality`, *index* the rest.
Step 5 is not carried out: *sectors* had already proved the theorem of Reeh and Schlieder for G5 by continuation in the angle of rotations.

**Result of the check.** The reduction is right. The one-particle duality has a complete proof with bounded operators only,
and it is short enough: ten modules. No hypothesis has to be added, and vacuum uniqueness, strong additivity and the split property are not used.

> **Target.** `LocalMobiusNet.isHaagDual (A : LocalMobiusNet H) : A.toCircleNet.IsHaagDual`

## Sources read

- Longo, Lectures on Conformal Nets, Part I (`refs/longo/LN-Part1.pdf`): Prop. 2.1.10 (invariant standard subspace), Thm 2.2.1
  (one-particle Borchers), Prop. 2.5.1 (the reduction), Thm 3.2.1 (Reeh-Schlieder), Thm 3.3.1 (duality). Part II: Thms 6.2.2, 6.2.3.
- Rieffel and Van Daele, Pacific J. Math. 69 (1977) (`refs/rieffel-van-daele/rvd77.pdf`): Definition 2.1, pp. 188-189, the bounded
  operator R = P + Q for two closed real subspaces. With Q the projection onto iK it is 2X below. The identities below are derived here.

No new theorem is claimed. The advisor's reduction is Longo's Prop. 2.5.1 (a), with a direct argument in place of strong resolvent convergence.
Differences from Longo: no unbounded operator, no modular conjugation J, no Bisognano-Wichmann property (it is not proved, only what duality needs).

## The proof

Notation: K standard subspace, K′ its symplectic complement, P the real projection onto K.
Write P = X + B with X complex linear and B antilinear, and Y = 1 − X.

**1. Reduction.** N ≤ M, Ω cyclic for M′, and xΩ in the closure of N_sa Ω for every x ∈ M_sa. For a′, b′ ∈ M′ and n′ ∈ N′,
⟨n′x a′Ω, b′Ω⟩ = lim ⟨n′nᵢa′Ω, b′Ω⟩ = lim ⟨n′a′Ω, nᵢb′Ω⟩ = ⟨x n′a′Ω, b′Ω⟩. So x ∈ N″ = N.

**2. Algebra of one projection.** P² = P gives B² = XY and BX = YB. X and Y are injective because K is standard. K′ has X′ = Y, B′ = B.
Put D(t) = (Y/X)^{it}. Then D(t) commutes with X and B, so it preserves K and K′, and D_{K′}(t) = D(−t).
For x ∈ K, Yx = Bx. The function g(z) = Y^{1−iz}X^{1+iz}x is holomorphic and bounded for 0 ≤ Im z ≤ 1/2,
g(t) = D(−t)XYx ∈ K, and g(t + i/2) = D(−t)Y^{3/2}X^{1/2}x ∈ K′, because (Y + B) fixes Y^{3/2}X^{1/2}x. XYK is dense in K.

**3. An invariant standard subspace is everything.** Let L ⊆ K be standard and D_K(t)L = L.
(a) A bounded linear A that commutes with all D_K(t) commutes with X_K, and an antilinear one satisfies A X_K = Y_K A.
Proof: with N(z) = Y^{2+iz}X^{2−iz} the function N(−z) A N(z) (with z̄ on the right for antilinear A) is holomorphic for |Im z| < 2
and constant on the real line. Its value at z = i gives YAX = XAY, respectively YAY = XAX, after cancelling injective factors.
(b) Apply (a) to P_L = X_L + B_L. From P_L P_K = P_K P_L = P_L: B_L B_K = X_L Y_K and B_K B_L = Y_K X_L. So
X_L²Y_K² = B_L B_K² B_L = X_K Y_K X_L Y_L. Cancel X_L and Y_K: X_L Y_K = X_K Y_L, hence X_L = X_K.
(c) P_K − P_L = B_K − B_L is antilinear and a projection, so it equals its square, which is linear. It is 0.
This replaces the core argument of Longo's Prop. 2.1.10.

**4. Positive translations.** R(θ), V(s), T(a): rotations, dilations, translations. In the group, V(λ)R(2ae^{−λ})V(−λ) → T(a) as λ → ∞.
With a Gaussian G_ε of integral one let A_ε(ζ)ξ = ∫ G_ε(u − ζ)T(u)ξ du, an entire function of ζ. For Im ζ ≥ 0,
‖A_ε(ζ)ξ − A_δ(ζ)ξ‖ ≤ ‖A_ε(0)ξ − A_δ(0)ξ‖: for the conjugated rotations this is seen on the weight vectors, whose weights are ≥ 0,
and it passes to the limit λ → ∞ by dominated convergence. So A_ε(ζ)ξ converges as ε → 0, uniformly in the closed half-plane.
The limit S(ζ) is a contraction, continuous for Im ζ ≥ 0, holomorphic inside, and S(a) = T(a).

**5. Reeh-Schlieder.** Let η ⊥ A(I)Ω, I = (0,∞), b ∈ A(I), and f the extension of ⟨η, T(a)bΩ⟩. f = 0 for a ≥ 0. The function
f(z)·conj f(−z̄) is bounded and vanishes on the real line, so it is 0 by Phragmén-Lindelöf, and f = 0. So the closure of A(I)Ω is invariant
under T, and in the same way under T′(a) = R(π)T(−a)R(−π), which maps x to x/(1 + ax). T and T′ generate the group, and the group acts
transitively on arcs, so the closure is the same for all arcs. It is invariant under all A(J) and contains Ω, so it is H.

**6. Borchers.** T has a contractive extension, T(−a) = T(a)*, and T(a)K ⊆ K for a ≥ 0. Let g be as in 2 for x ∈ K, and h the same for K′ and x′ ∈ K′.
F(z) = ⟨h(−z̄), S(e^{2πz}a)g(z)⟩ is bounded on the strip 0 ≤ Im z ≤ 1/2. It is real on the lower line, since D(−t)XYx ∈ K, and on the
upper line, where h ∈ K, g ∈ K′ and the parameter is −e^{2πt}a. By Phragmén-Lindelöf for e^{±iF}, Im F = 0, so F is constant.
Hence D(t)T(a)D(−t) = T(e^{−2πt}a).

**7. One-particle duality.** K(I) covariant, isotone, local, I = (0,∞). By 6 for T on K = K(I) and for T′(−a) on K′, z(t) = D(t)V(2πt) commutes with
T and T′, so with the whole group. With w = R(π), wI = I′:
D(t)K(I′) = V(−2πt)U(w)z(t)K = V(−2πt)U(w)D(t)V(2πt)K = V(−2πt)K(I′) = K(I′). So 3 applies to K(I′) ⊆ K(I)′. Other arcs follow by covariance.
This does not need z to be a group or to be trivial.

**8. The net.** K(I) is the closure of A(I)_sa Ω. It is standard by 5 and locality. For x ∈ A(I)′ self-adjoint, xΩ ∈ K(I)′ = K(I′).
Apply 1 with N = A(I′) and M = A(I)′.

**Sanity checks.** The identities of 2 hold numerically to 1e−15 for a random standard subspace of ℂ⁴ (`scratch/index/std.py`, not tracked).
That says nothing on 3 to 7, which have no finite-dimensional test. For the diagonal algebra on ℂ² for every arc, U trivial and Ω = (1,1)/√2,
the vacuum is not unique and duality holds, as the target says.

## Modules

| Module | Step | Rests on | Library and Mathlib | Missing | Size |
|---|---|---|---|---|---|
| `commutant-from-real-vectors` | 1 | – | `VonNeumannAlgebra` | – | small |
| `positive-translations` | 4 | – | `rotation-weights` (weights ≥ 0, total), `integral_cexp_quadratic`, dilations | the limit in the group, Gaussian averages | large |
| `standard-subspace-modular` (2), `invariant-standard-subspace` (3) | 2, 3 | – | `StandardSubspace`, `stripUnitary`, `cfc` | complex powers holomorphic in the exponent, everything on X and B | large |
| `one-particle-borchers` | 6 | modular | `PhragmenLindelof.horizontal_strip`, open mapping | – | medium |
| `mobius-generators` | 5, 7 | – | `SL2.transvection_induction` | transitivity on arcs, generation of PSL₂ by T, T′ | small |
| `reeh-schlieder` | 5 | – | verified for G5 on `t3/chiral-ground-states`, output `cyclic_separating`, with another proof | – | done |
| `standard-net-duality` | 7 | translations, modular, Borchers | Möbius action | shares the group facts with Reeh-Schlieder | medium |
| `mobius-net-haag-duality` | 8 | 1, 5, 7 | `ClosedRealSubspace` | – | small |
| `uniform-inverse-mobius-net` | corollary | the target | `conformal-net-hypotheses` | – | derived |

Two new definitions: the modular unitary (with the linear part X of the projection), and "contractive extension to the upper half-plane".

## Risks

1. Holomorphy of z ↦ Y^{1−iz}X^{1+iz} in the operator norm or on vectors. Standard, but nothing in the library has it.
2. Step 4 has the most analysis. If it gets stuck, the smaller result is the target with the hypothesis `HasUpperExtension` for the translations.
3. Orientation and signs in 6 and 7. They agree with Longo's Thm 2.2.1 (∓2πt) and with `mobiusDilate_mul_translate_mul_neg`.

## What the result removes

The hypothesis `IsHaagDual` in `uniformInverse_conformalNet` and in its finite-index form. The split property and strong additivity remain
hypotheses there. G10 and G11 lose the hypothesis wherever their net is a `LocalMobiusNet`. The general theorems on a `CircleNet` keep it, because
a net without Möbius covariance need not be Haag dual.
