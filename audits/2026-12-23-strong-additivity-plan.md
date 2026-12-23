# G18. Strong additivity from the split property and a finite two-interval index: plan

Orchestrator *site*, Claude Opus 5.6, 2026-12-23. A study with a proof on paper. Nothing is verified in Lean. The advisor read section 2. A fresh
reader (`2026-12-23-strong-additivity-review.md`) found it sound with repairs, no blocker and no major. The repairs F1 to F9 are entered below.

**Verdict.** Provable with our tools. There is a direct proof on paper with bounded operators only. It uses no modular theory, no orbifold
net, no representation theory of the net, and no limit in which the gap closes.

> **Target.** Let A be a local Möbius-covariant net with unique vacuum, diffeomorphism covariant, Haag dual on the circle, spatially split
> (`HasSpatialSplit`), with finite index for one pair of arcs (`HasFiniteIndexPair`), on a separable space. Then A is strongly additive.

Haag duality comes from G14, `HasSpatialSplit` and factors from G15, separability from trace-class heat. So with G14 and G15 the chiral
theorem asks of a net: unique vacuum, diffeomorphism covariance, finite two-interval index, trace-class heat.

## 1. What the literature proves

Longo and Xu, arXiv:math/0309366v3 (`refs/sectors/`), Theorem 5.3, p. 24: a diffeomorphism covariant irreducible net with split and
μ_A < ∞ is strongly additive. μ_A is the Jones index of A(E) ⊂ A(E′)′ with all arcs of the *circle* (p. 2). Our dual algebra is that of
the line, which is at least as large, and equal with strong additivity. So our hypothesis implies theirs, by restricting the expectation. Their proof has three parts.

- Lemma 4.8: the two-interval inclusion is irreducible. Proof through the soliton of A ⊗ A given by the square root map, its restriction to
  the flip orbifold, and the theorem that local and global intertwiners agree for covariant representations of finite index (Guido–Longo).
- Lemma 5.4: an expectation A(ℝ∖I)′ → A(I) as a weak limit when the second interval shrinks to the point at infinity (from KLM, Prop. 2).
- Lemmas 5.1 and 5.2: A(I∖p) ⊂ A(I) ⊂ A(ℝ∖I)′ is a basic extension, and a simple subfactor with a normal expectation is everything.
  This needs the modular conjugation, the Takesaki–Jones projection and Takesaki's theorem.

A transcription would be long: orbifold sectors and Tomita–Takesaki theory for a second state. The proof below replaces all three parts.

## 2. The direct proof

**Idea.** An element of A(J∖p)′ that is not in A(J)′ would be a charge sitting at the single point p. If such charges form a finite-dimensional
space, dilations at p act on it by bounded maps, so the charge has scaling dimension 0, so it does not feel a translation of p. Then it is not there.
Finite index gives the finite dimension. The split property gives a state that the dilations at p preserve.

**Setting.** I is an arc, J = I′ its open complement, p ∈ J, and J₋, J₊ are the two components of J∖p, in this order. Put
M = (A(J₋) ∨ A(J₊))′ ⊇ A(I) = N. By Haag duality A(J)′ = N, so *strong additivity for J and p is the statement M = N*.
α_g is conjugation by U(g), g a diffeomorphism. If g fixes an arc pointwise, U(g) commutes with its algebra.

For q ∈ J₊, q not the endpoint of J, let V = (p,q). Then I and V have disjoint closures, with gaps K₁ = J₋ and K₂ = (q, end of J) ⊂ J₊. Put
P = A(I) ∨ A(V) and P̂ = (A(K₁) ∨ A(K₂))′. So P ⊂ P̂ and M ⊂ P̂. Finite index for one pair gives it for all pairs (`index-from-one-pair`), so there are a normal
expectation E : P̂ → P and λ > 0 with E(x) ≥ λx for x ≥ 0. (If I or V is not bounded, apply a Möbius map first.)

*Coordinates.* Take the Möbius coordinate u in which V = (0,∞) and p = 0. Choose diffeomorphisms of the circle
- b: the identity on I, equal to u ↦ u/2 on V, near p on the other side and near q on the other side. So b fixes p, q and the ends of J, and b^{−k}w → q for w ∈ V.
- n_t, |t| small: equal to u ↦ u + t near p, the identity outside a small neighbourhood of p, a smooth family, n₀ = 1.

Then b^k n_t b^{−k} = n_{t2^{−k}} κ_k, where κ_k is the identity near p (a neighbourhood that depends on k), on I and near the ends of J. So U(κ_k) ∈ A(J₋) ∨ A(J₊) up to a phase, and α_{κ_k} is trivial on M.

**Lemma A.** *Let 𝒯 ⊂ M be a finite-dimensional linear space with α_b(𝒯) ⊂ 𝒯 for all these b (all q). Then 𝒯 ⊂ A(I).*

Proof. Let W : H → H ⊗ H with W av W* = a ⊗ v for a ∈ A(I), v ∈ A(V). Let φ(y) = ⟨Ω⊗Ω, W y W* Ω⊗Ω⟩.
1. φ∘α_b = φ on P. On A(I), α_b is trivial. On A(V) it is α_Λ with Λ the Möbius dilation of V, since Λ⁻¹b fixes V pointwise. ω is Λ-invariant.
2. φ detects: if 0 ≤ y_k ∈ P is bounded and φ(y_k) → 0, then y_k → 0 strongly. For Ω⊗Ω is cyclic for A(I)′ ⊗ A(V)′, which commutes with WPW*.
3. Fix t > 0 small and x ∈ 𝒯, and put z = |α_{n_t}(x) − x|². Then z ∈ P̂: x lies in M, and α_{n_t}(x) commutes with A(n_t J₋) ⊇ A(K₁) and
   A(n_t J₊) ⊇ A(K₂), since n_t moves p into V. This is where t > 0 is used.
4. Let E_k = α_b^{−k} E α_b^k. It maps P̂ into P, and E_k(z) ≥ λz. With x_k = α_b^k(x) ∈ 𝒯 and s = t2^{−k} one has α_b^k(z) = |α_{n_s}(x_k) − x_k|², because
   α_{κ_k} is trivial on x_k. By 1, φ(E_k(z)) = φ(E(|α_{n_s}(x_k) − x_k|²)).
5. This tends to 0: the x_k stay in a ball of the finite-dimensional space 𝒯. With a basis t_i of 𝒯 it is at most a constant times
   Σ_i φ(E(|α_{n_s}(t_i) − t_i|²)), and φ∘E is normal and α_{n_s}(t_i) → t_i strongly as s → 0.
6. By 2, E_k(z) → 0 strongly. Since λz ≤ E_k(z), z = 0. So α_{n_t}(x) = x, and x commutes with A(n_tJ₋), where n_tJ₋ = (start of J, n_t p).
7. α_b is injective on 𝒯, so onto. Hence x = α_b^{−k}(x′) with x′ ∈ 𝒯, and x commutes with A((start of J, b^{−k}n_t p)) for all k. These arcs increase to
   (start of J, q). Now let q tend to the end of J. By inner continuity x commutes with A(J), so x ∈ A(J)′ = A(I). ∎

*Inner continuity* must not be cited from `CircleNetConsequences.lean`, where it is a consequence of strong additivity. It follows from Möbius covariance:
let g_ε → 1 be Möbius maps that fix the start of J and move its end inside. For a ∈ A(J), α_{g_ε}(a) lies in the algebra of a smaller arc and tends to a
strongly. So an x that commutes with the algebras of the smaller arcs commutes with a.

*Phases in 5.* For unit ξ the distance of U(n_s)ξ from the line of ξ tends to 0. Applied to ξ, η and ξ+η with ξ ⊥ η this gives phases c_s with c_sU(n_s) → 1 strongly,
and the adjoints too. So α_{n_s}(x) → x strongly.

**Step 1.** *M ∩ A(I)′ = ℂ.* Put 𝒯₁ = M ∩ A(I)′. It is preserved by α_b. It is finite-dimensional: for x ∈ 𝒯₁, x commutes with A(I) and with A(V), V ⊂ J₊, so
E(x) ∈ P ∩ P′ = ℂ (A(I) and A(V) are factors, and P ≅ their tensor product). So E is a state f on the von Neumann algebra 𝒯₁ with f(x) ≥ λ‖x‖ for
x ≥ 0. Orthogonal positive elements of norm 1 then number at most 1/λ, so dim 𝒯₁ < ∞. By Lemma A, 𝒯₁ ⊂ A(I) ∩ A(I)′ = ℂ.

**Step 2.** *A normal expectation F : M → N with F(x) ≥ λx for x ≥ 0.* Let J₁ be an arc with p ∈ J₁ and closure inside J, and ε the expectation for the
pair (I, J₁). M lies in its domain. F = ε|M works, once ε(x) ∈ A(I) for x ∈ M. The element y = ε(x) ∈ A(I) ∨ A(J₁) commutes with A(J₁∖p), because x does and
ε is bimodular. With W for the pair (I, J₁), WyW* commutes with 1 ⊗ A(J₁∖p), with 1 ⊗ A(J₁)′ = 1 ⊗ A(J₁′), and with A(I)′ ⊗ 1. By step 1 for the arc J₁′ and
the point p, A(J₁∖p) ∪ A(J₁′) has commutant ℂ. So WyW* = a ⊗ 1 with a ∈ A(I)″, and y = a. No gap is closed here.

**Step 3.** *M = N.* Let m be a one-element basis for F (`expectation-basis.exists`): F(m*m) = 1 and x = mF(m*x) for x ∈ M. Let θ(n) = F(m*nm), a unital
star homomorphism of N into N (`expectation-basis.hom`), with nm = mθ(n) by the expansion of nm. Put 𝒯 = {t ∈ M : nt = tθ(n) for all n ∈ N}. Then m ∈ 𝒯.
- α_b(𝒯) ⊂ 𝒯, since α_b preserves M and fixes N pointwise.
- 𝒯 is finite-dimensional. For t, t′ ∈ 𝒯 the element t t′* lies in M ∩ N′ = ℂ, so 𝒯 is a Hilbert space with ‖t‖² = tt*. Let t₁,…,t_k be orthonormal. The
  e_i = t_i*t_i are orthogonal projections commuting with θ(N). Let h_i = F(e_i) ∈ N ∩ θ(N)′, so Σh_i ≤ 1. With s = h_i^{1/2}, ms ∈ 𝒯, so
  d_i = (ms)(ms)* = m h_i m* is a scalar, and Σd_i ≤ ‖m‖². From s = F(m*ms), ‖h_i‖ ≤ ‖m‖²d_i. From h_i ≥ λe_i, ‖h_i‖ ≥ λ. So k ≤ ‖m‖⁴/λ.

By Lemma A, m ∈ A(I) = N. So M = mF(m*M) ⊂ N. ∎

**Trivial case.** The basis needs isometries in A(I) with orthogonal ranges (`split-arc-algebras.isometries`), which needs non-scalar arc algebras. If one
arc algebra is ℂ, all are by covariance, and strong additivity is trivial. `split-arc-algebras.scalars` assumes strong additivity and must not be cited; use
`reeh-schlieder.nonscalar`. The isometries need `HasSplitProperty`. It follows from `HasSpatialSplit` and Haag duality: W*(B(H)⊗1)W for the pair (J, I′) is a type I factor
that contains A(J) and commutes with A(I′).

## 3. The question of the gap

Closing the gap is not needed, and by itself it does not suffice. The expectations for the gap ε have weak limit points, with one λ for all cross ratios because
diffeomorphisms act transitively on pairs. Such a limit is an expectation of finite index from A(I) onto A(I₁) ∨ A(I₂), not equality. A spontaneously broken
symmetry in a massive theory should have just such an expectation (a heuristic remark without source, nothing here uses it). It is excluded by scale invariance at the point, and that is Lemma A.

Where each hypothesis enters: finite index: finite dimension of 𝒯₁ and 𝒯, and λz ≤ E_k(z). Split: the invariant normal state φ. Diffeomorphisms: b and n_t, which
are not Möbius. Unique vacuum: factors. Check against known examples: Vir_c with c > 1 is split and not strongly additive. There the index is infinite, and the finite
dimension fails. This is consistent with the proof, but no independent test of it.

## 4. Can the main theorem do with less than strong additivity?

There is no point in it. With split, diffeomorphism covariance and finite index strong additivity is a consequence, so no weaker assumption gives more nets.
64 Lean files mention `IsStronglyAdditive` (found by a search, I did not go through their proofs). The general form in which it is
used is `arc-generation.generated`: the algebra of an arc is generated by the small arcs that miss a finite set of points. Removing even one point is strong additivity.

## 5. Modules

| Module | Content | Inputs | Lean, estimate |
|---|---|---|---|
| `point-dilation` | b, n_t, κ_k; U(κ_k) ∈ A(J₋) ∨ A(J₊); α_{n_s}(x) → x strongly | `four-point-diffeo`, `mobius-diffeo`, `fixed-arc-implementers`, smooth joining | 500 lines |
| `point-charge-trivial` | Lemma A | `point-dilation`, `two-arc-gap-index`, G14 (Haag duality), `HasSpatialSplit`, `reeh-schlieder`, vacuum invariance, inner continuity | 400 |
| `finite-index-relative-commutant` | step 1: finite dimension from E(x) ≥ λx, pure operator algebra | none | 200 |
| `intertwiner-space-finite` | step 3: 𝒯 is finite-dimensional, pure operator algebra | `expectation-basis` | 200 |
| `strong-additivity-from-finite-index` | steps 1 to 3 for the net, trivial case, Target | the four above, `arc-algebra-factor`, `split-arc-algebras` | 400 |
| `uniform-inverse-…` | headline without strong additivity | G14, G15, this | 100 |

No new definition is needed. The three modules in the middle of the table and `point-dilation` can start at once from statements.

## 6. Risks

- `point-dilation` is the tedious one: explicit diffeomorphisms in a Möbius coordinate, and their products near p. The operator algebra is short.
- α_{n_s}(x) → x: `IsProjectivelyContinuous` speaks of |⟨η, U(h_s)ξ⟩|, so phases have to be chosen. Something like it may exist in the library already.
- The argument is new to me, and I have not searched whether it is known. So a fresh reader should try to break it, above all Lemma A, points 3, 4 and 7.

## 7. Decision points for the advisor

1. Go ahead with the modules above, after a fresh reader has read section 2? I recommend it.
2. Hypothesis `HasSpatialSplit` instead of `HasSplitProperty` in the target. G15 supplies it. The reason first given here was wrong (F3 of the review): in `SpatialSplit.lean`
   strong additivity serves only the case of scalar arc algebras, so for a Möbius net the split property alone gives the spatial form. The advisor decided for `HasSpatialSplit`. The hypothesis hAdd of the present headline would then be replaced, not proved literally.
3. The truth `split-net-finite-uncountable-dichotomy` leaves the headline. It stays in the database.
