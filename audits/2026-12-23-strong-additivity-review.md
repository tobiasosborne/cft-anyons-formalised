# Review of the plan "Strong additivity from the split property and a finite two-interval index"

Independent reader, Claude Opus 5.6, 2026-12-23. Read: `audits/2026-12-23-strong-additivity-plan.md` (sha256 40d7fd0c…), the seven definition files
it rests on, the interfaces of the modules it cites, `Results/Nets/SpatialSplit.lean`, `SplitArcAlgebras.lean`, `CircleNetConsequences.lean`, and Longo–Xu
math/0309366v3, pp. 1–3 and 17–24. No Lean was written or built.

## Verdict: SOUND WITH REPAIRS

I derived every step of section 2 again and found no false step and no step that needs a new idea. Lemma A, steps 1 to 3 and the Target are correct on
paper. The repairs concern the inputs: two facts that section 2 uses are in the library only with strong additivity, or with the other form
of the split property, as a hypothesis. Both have proofs of a few lines without it. No blocker, no major.

Haag duality (G14) and factoriality of the arc algebras (G15) are inputs that are not verified in Lean today.

| | Grade | Place | Finding |
|---|---|---|---|
| F1 | minor | Lemma A, point 7; §5 table | Inner continuity is in the library only as a consequence of strong additivity |
| F2 | minor | step 3, trivial case; Target | The isometries need `HasSplitProperty`, the Target assumes only `HasSpatialSplit` |
| F3 | minor | §7, point 2 | The reason given is wrong: the split property alone suffices, strong additivity is not needed for the spatial form |
| F4 | minor | trivial case | `split-arc-algebras.scalars` assumes strong additivity and must not be cited; covariance must be used |
| F5 | minor | §5 table | Inputs missing for `point-charge-trivial` |
| F6 | nit | Lemma A, coordinates | κ_k must also be the identity near the ends of J |
| F7 | nit | Lemma A, point 5; §6 | α_{n_s}(x) → x needs a short argument with phases, given below |
| F8 | nit | §3 | "do converge" and the massive example are not proved or cited; the check on Vir_c is not independent |
| F9 | nit | §§1, 2, 4 | wording and counts |

## Findings and repairs

**F1.** `CircleNet.IsStronglyAdditive.isInnerContinuous` (`CircleNetConsequences.lean`) assumes strong additivity. I found no version for a general net without it.
Citing it in Lemma A would make the proof circular. *Repair.* Let J be an arc and w_ε → e its end point e from inside. Take Möbius maps g_ε → 1 that fix
the start of J and move e to w_ε (parabolic). For a ∈ A(J), α_{g_ε}(a) ∈ A((start of J, w_ε)) and α_{g_ε}(a) → a strongly by the strong continuity of U on the
Möbius group. If x commutes with all A((start of J, w_ε)), it commutes with a. For inner continuity at both ends use
u ↦ (u+ε)/(εu+1) on (0,∞). Only Möbius covariance is used. So the claim in the plan is right, and it deserves its own small lemma.

**F2.** `split-arc-algebras.isometries` has the hypothesis `HasSplitProperty`, a type I factor between nested arc algebras. The Target has only
`HasSpatialSplit`. *Repair, best:* assume `HasSplitProperty` in the Target, see F3. *Repair, second:* derive it. For J compactly inside I take W for the pair
(J, I′) and F = W*(B(H)⊗1)W. F is a type I factor, contains A(J) and commutes with A(I′), so F ⊆ A(I) by Haag duality.

**F3.** §7 says that the spatial form needs "a comparison of projections that we do not have without strong additivity". In the verified proof of
`CircleNet.HasSplitProperty.hasSpatialSplit` the hypotheses `hadd` and `hHD` are used only in the case of scalar arc algebras (`SpatialSplit.lean:301–303`).
The absorption argument uses the isometries of `split-arc-algebras.isometries`, which needs neither. For a `LocalMobiusNet` the scalar case is covered
by `reeh-schlieder.nonscalar`: either dim H = 1, or no arc algebra is scalar. *Consequence.* On a separable space `HasSplitProperty` gives `HasSpatialSplit` for
every local Möbius net. The Target can be stated with `HasSplitProperty`, as in the literature and in `LocalMobiusNet.IsCompletelyRational`, and hAdd of
the present headline is then discharged literally. It also removes the dependence of G18 on the output `spatial` of G15.

**F4.** `split-arc-algebras.scalars` (one scalar arc algebra makes all scalar) assumes strong additivity. The plan says "by covariance", which is right: the Möbius
group is transitive on arcs. In Lean use `reeh-schlieder.nonscalar`; for dim H = 1 every operator is a scalar and strong additivity is immediate.

**F5.** `point-charge-trivial` also needs the split form, `reeh-schlieder` (Ω is cyclic for A(I)′ and A(V)′), vacuum invariance, the inner continuity of F1 and the density
argument that φ∘α_b = φ on products gives it on P. The Lean target `HasSpatialSplit` gives W only on products ab, so P ≅ A(I) ⊗ A(V) should be used in the form
"WPW* commutes with A(I)′⊗1 and 1⊗A(V)′", which is all that points 1 and 2 and steps 1 and 2 need. No commutation theorem for tensor products is required.

**F6.** The text says that κ_k is the identity near p and on I. To put U(κ_k) into A(J₋) ∨ A(J₊) by clause (D2) the moved points must have closure inside J₋ ∪ J₊,
so κ_k must be the identity near the two ends of J as well. This holds: κ_k moves only points of b^k(supp n_t) ∪ supp n_s, a compact subset of J.
It holds even if b is the identity only on I itself. κ_k is then the product of its two halves, both smooth because κ_k = 1 near p.

**F7.** From |⟨η, U(n_s)ξ⟩| → |⟨η,ξ⟩|: for unit ξ the distance of U(n_s)ξ from ⟨ξ,U(n_s)ξ⟩ξ tends to 0. Applied to ξ, η and ξ+η with ξ ⊥ η this shows that the phases for
different vectors agree in the limit. So c_sU(n_s) → 1 strongly for one choice of phases c_s, its adjoints too, and α_{n_s}(x) → x strongly.
I found no ready statement of this in the library. A convenient family is n_t(u) = u + tχ(u) with a bump function χ, jointly smooth, and a diffeomorphism for
|t|·sup|χ′| < 1. The group law of a flow is not needed.

**F8.** (a) For the pairs with a closing gap only the existence of weak limit points is clear, as in Longo–Xu, Lemma 5.4. Nothing in section 2 uses it. (b) The remark on spontaneously broken
symmetry has no source. (c) For Vir_c, c > 1, infinite index is a consequence of the theorem under proof (split, not strongly additive), so it is
consistent with the proof but does not test it. Longo–Xu, p. 3, give the failure of strong additivity, citing Buchholz and Schulz-Mirbach.

**F9.** §1: "which is larger without strong additivity" should read "at least as large, and equal with strong additivity". The natural cone does not occur in the paper on
pp. 23–24; the Takesaki–Jones projection and the geometric modular conjugation do. §2, step 3: nm = mθ(n) is not in `expectation-basis.hom`, it is `expand` applied to
nm. §4: 64 files under `lean/CftAnyons` contain `IsStronglyAdditive`, not about 50.

## What I checked

**The maps.** In the coordinate u with V = (0,∞), p = 0, q = ∞ the arcs lie in the order K₂ = (−∞,e), I = (e,s), K₁ = (s,0) with e < s < 0. A smooth increasing b with b = u/2 on V,
near 0 and near −∞ and b = u near [e,s] exists, for example b(u) = u·2^{−w(|u|)} with a smooth w. At q it is the Möbius map u/2 on both sides, hence smooth there. A numerical model of b,
n_t, κ_k for k ≤ 8 (double precision, one script outside the repository) confirms: b and n_t are increasing; κ_k = 1 on I and on a neighbourhood of p of size about 2^{−k}, up to rounding;
κ_k preserves the sides of p; the moved points stay in a compact part of J; b^{−k}n_t p = 2^k t runs to q.
The neighbourhood of p shrinks with k. That is harmless, since only α_{κ_k}(x_k) = x_k is used, for each k separately. κ_k cannot be dropped, since b^k n_t b^{−k} does not tend to 1 in C¹.

**Lemma A.**
1. Phases cancel in α. Clause 4 of `IsDiffeomorphismCovariant` gives U(Λ) = z·A.U(m), which fixes Ω up to a phase. Λ⁻¹b fixes V pointwise, so U(Λ⁻¹b) commutes with A(V) by clause 3.
   φ∘α_b and φ are normal and agree on the products av, whose span is a weakly dense *-algebra in P. Correct.
2. ‖y_k^{1/2}(Ω⊗Ω)‖² = φ(y_k), and y_k^{1/2} commutes with A(I)′⊗A(V)′. Correct, with boundedness.
3. n_tJ₋ = (s,t) ⊇ K₁ and n_tJ₊ = (t,q] ∪ K₂ ⊇ K₂ exactly when n_tp ∈ V. For t < 0 the first inclusion fails. Correct.
4. b fixes both ends of K₁ and K₂, so α_b maps P̂ onto P̂ and P onto P, and E_k is defined. α_b^k α_{n_t} = α_{b^k n_t b^{−k}} α_b^k. For t > 0 the identity b^k n_t b^{−k} = n_s near p uses only
   that b is exactly u/2 on V, and near 0 on the left. x_k ∈ 𝒯 ⊂ M commutes with U(κ_k). Correct.
5. α_b is isometric, so ‖x_k‖ = ‖x‖ and the coefficients are bounded. |Σc_iy_i|² ≤ (Σ|c_i|²)Σ|y_i|² holds for operators. y → 0 strongly and bounded gives y*y → 0 strongly. E is normal in the sense
   of `IsNormalOn`. The convergence is uniform on the ball for this reason. Correct.
6. Correct. The constant λ is essential: a faithful expectation alone would not give z = 0.
7. Correct. t is fixed and the same for all elements of 𝒯. The lemma is applied for each q separately, so E, λ and t may depend on q.

**Step 1.** Bimodularity gives E(x) ∈ P ∩ P′. Its image under W commutes with A(I)⊗1 and A(I)′⊗1, hence with B(H)⊗1, and in the same way with 1⊗B(H), so it is a scalar. From f(x)1 ≥ λx follows
f(x) ≥ λ‖x‖. A von Neumann algebra with at most 1/λ orthogonal projections is finite-dimensional. 𝒯₁ is α_b-invariant for every q. Correct.

**Step 2.** The gaps of (I,J₁) lie in J₋ and J₊, so M is in the domain. WyW* commutes with A(I)′⊗1 and with 1⊗S for a self-adjoint set S that contains A(J₁∖p) and A(J₁)′ = A(J₁′). Step 1 for the
arc J₁′ and p says S′ = ℂ, so WyW* commutes with 1⊗B(H). Hence y = a ∈ A(I). F fixes N because N lies in the range algebra. Correct. Step 1 is used before step 2 and does not use it.

**Step 3.** n(tt′*) = tθ(n)t′* = t(t′θ(n*))* = t(n*t′)* = (tt′*)n. So tt′* ∈ M ∩ N′ = ℂ. e_ie_j = t_i*(t_it_j*)t_j = δ_ij e_i. h_i commutes with θ(N) because
θ(N) ⊂ N. Σd_i = m(Σh_i)m* ≤ mm* = ‖m‖². F(m*ms) = F(m*m)s = s gives ‖h_i‖ = ‖s‖² ≤ ‖m‖²‖ms‖² = ‖m‖²d_i. e_i ≠ 0 gives ‖h_i‖ ≥ λ. So k ≤ ‖m‖⁴/λ. Correct.
Example by hand: M = N ⋊ G, m = Σ_g u_gs_g*: ‖m‖² = |G|, λ = 1/|G|, dim 𝒯 = |G| ≤ |G|³.
α_b fixes N pointwise (clause 3), so θ and 𝒯 do not depend on b or q, although 𝒯 depends on m. m is chosen once. So Lemma A applies for all q.

**Definitions.** `twoArcDual` is the commutant of the bounded arcs only, so it contains the circle version P̂ = (A(K₁) ∨ A(K₂))′ and `twoArcAlgebra` ⊆ P̂. The restriction of E to P̂ satisfies every field of
`IsNormalExpectation` and keeps λ. No strong additivity at ∞ enters, and `two-arc-dual-circle`, which assumes it, is not needed. `index-from-one-pair.main` gives all pairs of bounded arcs with
disjoint closures; other pairs are moved by a Möbius map, for which P̂ is covariant. `expectation-basis.exists` needs a separable space, the bound and the isometries in N, all available after F2.
`IsStronglyAdditive` quantifies over I₁, I₂ with I∖{p} = I₁ ∪ I₂; by connectedness these are J₋ and J₊ in some order, and M = N gives its equality after taking commutants.

**Does it prove too much?** These tests are from my knowledge of the examples, not from sources read today, unless a page is given.
- *Two-interval inclusion P ⊂ P̂.* The argument does not give index 1. The space {t ∈ P̂ : nt = tθ(n), n ∈ P} is finite-dimensional, but α_b does not fix P pointwise, so it is not invariant. An element of P̂
  need not commute with A((p,q)), so α_{κ_k} is not trivial on it. The argument does show P′ ∩ P̂ = ℂ: Lemma A works at p for this
  space (κ_k moves only points of K₁ and V), which removes the cut at p, and step 1 does the rest. This is Longo–Xu, Lemma 4.8.
- *Vir_c, c > 1.* Covariant, split, not strongly additive (Longo–Xu, p. 3). There is no E with a bound, so Lemma A, step 1 and step 2 have no input. No conflict.
- *U(1) current; Vir_1.* Strongly additive with infinite index. Outside the hypotheses, and no conflict with a step.
- *Fixed points of a finite group.* Finite index, and strong additivity is the known result. Compact infinite groups: infinite index, outside the hypotheses.
- *Derivatives of the U(1) current.* Möbius covariant, Haag dual on the circle, not strongly additive: extra elements do sit at one point. Not diffeomorphism covariant, and the index is infinite. The
  proof uses both hypotheses, so this is the example that shows where it would break.
- *Diagonal net on ℂ².* No unique vacuum. Arc algebras are not factors, and it is not spatially split. Step 1 fails at P ∩ P′ = ℂ.
- *Generalised free fields.* Without the split property there is no invariant normal state φ, and points 1, 2 and 6 have no substitute.

Every hypothesis is used: finite index in points 4 to 6, step 1, step 2 and the bound on k; split for φ, for P ∩ P′ = ℂ, for the slice argument and for the isometries; diffeomorphisms for b, n_t, κ_k and for one pair ⇒ all pairs;
unique vacuum for factors; Haag duality in A(J)′ = N and A(J₁)′ = A(J₁′); separability in `expectation-basis.exists`.

**Section 1 against the source.** Theorem 5.3 (p. 24), Lemma 4.8 (p. 20), Lemmas 5.1, 5.2 (pp. 23, 24) and 5.4 (p. 24) are reported correctly, and so are the standing assumptions and μ_A (p. 2). "Local conformal net" there means
diffeomorphism covariant and irreducible. The reference for local and global intertwiners is Guido and Longo, [25]. The implication from our index hypothesis to theirs is right. So the Target is a
known theorem, and only the proof is different. Step 1 proves that three points can be removed; Longo and Xu remove four and get the rest from the basic extension.
I did not search the literature for the argument of section 2.
