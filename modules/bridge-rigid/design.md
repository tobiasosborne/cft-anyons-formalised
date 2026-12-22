# Design: from finite two-interval index to charge cancellation (chiral case)

2026-12-22, Claude Opus 5.6. On paper. Reviewed by GPT-6.2 Sol (`review-1.md`): route D stands after minor repairs, the definition stands. The repairs are
in the last section; the text before it is as reviewed, so "unreviewed" there is out of date. Marks: [read] = I opened the source, [derived here] = my argument, [not found].
"img" after a page means that I looked at the page image; otherwise the quote is from the text layer.

## Summary

1. Finite index can be stated without index theory. KLM themselves define it by the Pimsner-Popa inequality (p. 6), so condition (d) is literally
   "there are a conditional expectation `E` and `c > 0` with `c x ≤ E(x)` for all `x ≥ 0`". We add "normal", which is automatic. No equivalence theorem is needed.
   The equivalence with Kosaki's index is Choda-Hiai, Theorem 1.1. Its hypotheses hold for `A(E) ⊂ Â(E)`, except for the trivial net.
2. The KLM truths apply to the chiral net once the vacuum is unique. That follows from `dynamics`. The star alone carries no Möbius covariance.
   The final theorem holds for the trivial net. The constant net on ℂ² is excluded only by irreducibility and split, so both must be hypotheses.
3. **Route K** (the KLM theorems cited): ours is a dictionary and a composition of two isometries. The composition is checked in Lean (scratch).
4. **Route D** (new here): a direct proof on paper from finite index and the star's other fields to `HasChargeCancellation`, with no literature input,
   no modular PCT and no sectors. Its algebraic core is checked in Lean (scratch). The net part is unreviewed.
5. Ising, and every Virasoro net with c < 1, satisfies the full hypothesis, by Kawahigashi-Longo, Corollary 3.4, and the audit of the other fields.
6. Recommendation: have route D reviewed independently. If it stands, make it the module. Otherwise use route K. The definitions of §5 serve both.

## Open and weak points

- **Route D is my own argument.** I found no source that states its conclusion without modular PCT. I read it through twice and found no gap, but nobody else has.
  Checked in Lean: §3.3 steps 2 and 3, the change of basis in step 4, basis ⇒ bound. Not in Lean: existence of the basis (step 1), Lemma L, growth, steps 5 to 8.
- Route K rests on KLM Corollary 39 for reducible `ρ` of infinite multiplicity, where the proof in the paper is one sentence, "by Proposition 59" (p. 27, img; it means Corollary 59).
- That normality of `E` is automatic is quoted by Frank from Popa, which I did not open. Our definition demands normality, so nothing rests on this except that it equals KLM's.
- Not opened: Longo, Index of subfactors I and II; Kosaki 1986; Popa's CBMS notes; Popa, Ann. Sci. ENS 1999; Baillet-Denizeau-Havet. The servers sent a web page or I had no copy.
- Uniqueness of the vacuum from `dynamics` (§2.2) is on paper only. `scratch/bridge-rigid/Net.lean` has a `sorry` there and nowhere else.
- KLM Appendix B, p. 36, says that arc algebras are properly infinite "automatically" under split. Without covariance this is false (§2.4). It does not affect the chiral case.
- KLM's own computation for Ising (p. 30) is a remark, not a proof. The source to cite is Kawahigashi-Longo, Corollary 3.4, which itself cites Longo and Xu.

## 1. Finite index without index theory

### 1.1 The sources

- **KLM p. 6 (img)** [read]: "If N ⊂ M are von Neumann algebras, we shall say that N ⊂ M has finite-index if the Pimsner-Popa inequality [38] holds, namely there exists λ > 0 and a
  conditional expectation E : M → N with E(x) ≥ λx, for all x ∈ M₊, and denote the index by [M : N]_E = λ⁻¹ with λ the best constant". The minimal index is the infimum over `E`. So
  `[Â(E) : A(E)] < ∞` in Definition 8 (d), p. 10, *means* the inequality. The truth `klm-complete-rationality` says "minimal index", which is the same finiteness.
- **Choda-Hiai**, Entropy for canonical shifts II, Publ. RIMS 27 (1991), Theorem 1.1, p. 464 (img) [read]: "Let N ⊂ M be factors where M is not finite dimensional. Then for every
  E ∈ ℰ(M,N), (Index E)⁻¹ = max{λ ≥ 0 : E(x) ≥ λx, x ∈ M₊}." Here ℰ(M,N) are the faithful normal conditional expectations, the algebras are σ-finite, and Index is Kosaki's.
  By (1.2) there, "if Index E < ∞ for some E …, then … Index E < ∞ for all E", so one `E` is enough.
- **Frank**, arXiv:math/9809152v2, p. 1 (img) [read]: "Conditional expectations of finite index on von Neumann algebras have remarkable properties: they are automatically normal and faithful
  ([16, Prop. 1.1])". [16] is Popa, not opened.
- **Frank-Kirchberg**, arXiv:math/9804074v3, Theorem 1, p. 3 [read]: `K·E − id` positive for some `K` is equivalent to `L·E − id` completely positive for some `L`. So the choice does not matter.
- **Longo-Xu**, arXiv:math/0309366v3, p. 33 [read], for an infinite factor: "d(ρ) < ∞ is equivalent to the existence of a conjugate sector", with `d` defined by the Pimsner-Popa bound.
- **Pimsner-Popa** 1986, Theorem 2.2, p. 70 [read], is for II₁ factors only. It must not be cited for our type III inclusions.

### 1.2 The hypotheses for `N = A(E) ⊂ M = Â(E)`

| Hypothesis | From | State |
|---|---|---|
| `A(I)` a factor | `haag`, `additive`, irreducible: `A(I) ∩ A(I)'` commutes with `A(I)` and `A(I')`, which generate everything | `audits/2026-12-22-net-hypotheses.md` §2, paper |
| `A(E)` a factor | `split`: `A(E) ≅ A(I₁) ⊗̄ A(I₂)` | paper |
| `Â(E)` a factor | its commutant is `A(G₁) ∨ A(G₂)` for the two gaps `G₁, G₂` on the circle, whose closures are disjoint | paper |
| infinite, so not finite-dimensional | `split-arc-algebras.isometries`, unless some arc algebra is scalar. Then all are, by `split-arc-algebras.scalars` | verified |
| σ-finite | `H` separable, `heat-separability` | verified |
| irreducible, `A(E)' ∩ Â(E) = ℂ` | an element commutes with all bounded arc algebras that miss the four end points; strong additivity and `line-interval-duality.line_irreducible` | short |

Choda-Hiai does not apply to the trivial net, since there `M = ℂ`. The inequality holds there with `E = id`, `c = 1`, and Kosaki's index is 1, so the two notions agree anyway.

### 1.3 Rival formulations

| Formulation | Relation | Verdict |
|---|---|---|
| **P**: `∃ E` normal, `∃ c > 0`, `c x ≤ E x` | KLM's own definition | **take this**: literal, and needs only `IsNormalOn` and the operator order |
| **B**: `∃ E, m`, `E(m*m) = 1`, `x = m E(m*x)` | B ⇒ P with `c = ‖m‖⁻²` (Lean, scratch). P ⇒ B is Frank p. 2 (img) for properly infinite algebras, and §3.3 step 1 | best tool, but not the literature's definition; prove it from P |
| **C**: a conjugate, or a Q-system, for the inclusion | Longo-Rehren, hep-th/9411077, §2.8, p. 10; BDH, arXiv:1110.5671, Prop. 7.5 and Cor. 7.14 | needs bimodules or endomorphisms of infinite factors, and is close to the conclusion |
| Kosaki's `E⁻¹(1)` | Choda-Hiai 1.1 | needs spatial derivatives, not in Mathlib |

[derived here] Demanding normality loses nothing if `N` is a factor. If `E ≥ λ·id`, the normal part `Eₙ` of `E` also satisfies `Eₙ ≥ λ·id`. It is `N`-bimodular, so `Eₙ(1)` is a scalar
`t ≥ λ`, and `Eₙ/t` is a normal conditional expectation with bound `λ/t`.

## 2. Is the data of our net enough?

### 2.1 First the test: the constant net on ℂ² and the trivial net

**N1, constant net**: `A(I)` = diagonal matrices on ℂ² for every arc, vacuum `(1,1)/√2`, `U` trivial.

- True for N1: Haag dual (the diagonal algebra is its own commutant), strongly additive, inner continuous, `Â(E) = A(E)` with index 1, half-line PCT (complex conjugation).
- False for N1: irreducible, unique vacuum for `U = 1`, split (no factor lies between the diagonal algebra and itself), spatial split.
- Its charge cancellation is true: on N1 a localised `ρ` is the identity on the diagonal algebra. So N1 does not refute the *final* theorem even without split.
- It refutes *cited* hypotheses. "Every localised `ρ` contains an irreducible sector" is false for N1: a localised `σ` is the identity on the diagonal algebra, whose commutant is not ℂ. So a hypothesis over all nets must demand
  uniqueness of the vacuum (or irreducibility). KLM have it in "irreducible net".
- As a `LocalMobiusNet` N1 violates `dynamics` with `U(rot t) = stripUnitary X t`: `U = 1` forces `X = 1`, whose fixed space has dimension 2.

**N2, trivial net on ℂ**: completely rational with index 1, modular PCT by complex conjugation, one sector of dimension 1. Corollary 39 and the conjugates hold with `σ = η = id`, `R = 1`.
The final theorem holds: `trivialCircleNet_hasChargeCancellation` (Lean). Its finite two-interval index is proved in `scratch/bridge-rigid/Net.lean`.

### 2.2 The truths, one by one

| Truth | Applies to the chiral net as stated? | N1 | N2 |
|---|---|---|---|
| `klm-complete-rationality` (definition) | yes: (a) `line-interval-duality.line_dual`, (b) `additive`, (c) §3.1, (d) the new hypothesis; irreducible: `circle-net-consequences` | not an instance | instance |
| `klm-modular-pct` | yes, from the next line; KLM p. 11 (img): "This is automatic if A is conformal, see [4, 15]" | holds | holds |
| `mobius-net-modular-structure` | yes, once the vacuum is unique | excluded by irreducibility | holds |
| `klm-sector-decomposition` (Cor. 39) | yes | excluded | holds |
| `klm-pct-sector-conjugates` | yes | excluded | holds |
| `klm-dhr-line-restriction` | not needed: the library's `ρ` already lives on the line | does not apply | does not apply (not properly infinite), true directly |
| `klm-dhr-charge-transportability` | not needed: it is the library's `IsTransportable` | does not apply | does not apply, true directly |
| `klm-locally-normal-disintegration` | only inside the proof of Cor. 39 | excluded by split | holds |

This agrees with `audits/2026-12-22-truths-on-test-nets.md`. No truth needs a corrected statement. The care is needed in the Lean hypotheses (§5.2).

**Unique vacuum** [derived here]. In the chiral case `A : LocalMobiusNet H` and `A.U (mobiusRot t) = stripUnitary X t`. A vector fixed by `U` is fixed by `X^{it}` for all `t`, so by `X`
(`X` is injective), so it is a multiple of `Ω` by `eq_smul_vacuum_of_apply_eq`.

### 2.3 What the star does not carry

`IsRationalVacuumNet` speaks of a `CircleNet` and rotations. **Möbius covariance is not in it.** It comes only from the `LocalMobiusNet` of the chiral case. Hence modular PCT, and with it route K,
needs the chiral hypotheses. Route D needs neither.

### 2.4 A remark on "properly infinite"

KLM p. 36 [read]: proper infiniteness "is automatically true if is the split property holds, or if A is conformal (except, of course, for the trivial net …)". [derived here] Without covariance the
first half fails. Fix a point `p` and let `A(I) = M_n` on `ℂⁿ` if `I` contains some `(p, p+ε)`, and `A(I) = ℂ` otherwise. This net is local, irreducible, Haag dual, strongly additive and split, with
index 1, and no arc algebra is infinite. Rotation covariance excludes it. For our nets use `split-arc-algebras`, not this sentence of KLM.

## 3. Which steps are ours

### 3.1 Needed by both routes

1. **`HasSpatialSplit` and Haag duality give `HasSplitProperty`** [derived here]. Let `cl J ⊂ I` and take `W` for the arcs `J` and `I'`. Then `F = W*(B(H) ⊗ 1)W` is a type I factor, contains `A(J)`,
   and commutes with `A(I')`, so `F ⊂ A(I')' = A(I)`. Not in Lean. The converse is `spatial-split-from-split-property`. In the chiral case `trace-class-implies-split` gives it directly.
2. **Isometries.** By `split-arc-algebras` either every arc algebra is scalar, or every arc algebra contains `s_n`, `n ∈ ℕ`, with `s_m* s_n = δ_mn` and `∑ s_n s_n* = 1`. Verified.
3. **Scalar case.** If every arc algebra is scalar then `ρ(a) = a` on it by `map_smul` and `map_one`, and `η = id`, `T = 1` works.
4. **Two-interval algebras.** `twoArcDual` is the commutant of the *bounded* arcs that miss `I₁ ∪ I₂`, as in KLM Definition 8. It equals `(A(G₁) ∨ A(G₂))'` for the two gaps, `G₂ ∋ ∞`, by strong additivity
   at `∞` and inner continuity. This is the argument of `line-interval-duality.line_dual`, for two arcs. Not in Lean.

### 3.2 Route K: the KLM theorems as hypotheses

Let `ρ` be localised in `I` and transportable.

1. **Dictionary** [derived here]. `ρ` is a map of `B(H)` with arbitrary values off the local algebras. On each bounded `A(J)` it is a normal unital *-homomorphism, so it is contractive there and extends
   uniquely to the norm closure 𝔄 of the union. This extension is a transportable localised endomorphism in the sense of KLM p. 10. Conversely, an endomorphism of 𝔄 that is localised in `I` and transportable
   is normal on each bounded `A(J)`, because it is implemented there by a unitary, and maps `A(J)` into itself for `J ⊇ I` by `line_dual`. Off 𝔄 set it to 0. Everything we ask about concerns the `A(J)` only.
2. **One finite summand** [cited, Cor. 39]: an isometry `S` and an irreducible transportable `σ`, localised in `I`, with `ρ(a)S = Sσ(a)`. Ours: the summand's projection commutes with `ρ(𝔄)`, so it lies in `A(I)`
   by line duality, and it is equivalent to 1 because `A(I)` is a type III factor or ℂ. So `σ = S*ρ(·)S` can be localised in `I`. We need one summand, not the full sum.
3. **Its conjugate** [cited, proof of Theorem 9, p. 11 (img)]: "if σ = ρ̄, then there exists an isometry v ∈ A(I) such that vx = ρσ(x)v for all x ∈ A(I)". This is the order that we need. The conjugate exists by
   `ρ̄ = j·ρ·j` (same page, from modular PCT, citing Guido-Longo).
4. **Composition** [Lean, `theoremK`]: with `σ(η(a))R = Ra` put `T = SR`. For local `a`, `η(a)` is local by `endo`, so `ρ(η(a))SR = Sσ(η(a))R = SRa`, and `T*T = R*S*SR = 1`.

All mathematical content is in 2 and 3, hence in KLM. Ours is bookkeeping.

### 3.3 Route D: a direct proof [derived here, unreviewed]

**Credit** (added 2026-12-22, `audits/2026-12-22-conjugates-from-index-literature.md`). The formula `γ(a) = E(m*am)` and the expansion `x = m E(m*x)` are Longo-Rehren, hep-th/9411077, eqs. (4.2) and (4.3), p. 21, with
`m = λ^{1/2}v*`; the absorbing object is in BDH I and Henriques-Penneys. The statement was not found without PCT or covariance in the sources searched. KLM's proofs give it with about a page of additions, mainly the transport of one leg with the other fixed (`audits/2026-12-22-klm-without-pct.md`, unreviewed). So this is an adaptation of KLM without PCT and without sectors, not a new method.

**Claim.** Let `A` be a circle net on a separable space, rotation covariant, Haag dual, strongly additive and spatially split, with finite two-interval index in the sense P for all pairs of bounded arcs with
disjoint closures. Then `A` has charge cancellation.

The idea is that of KLM Lemma 11, Theorem 12 and the proof of Corollary 39: the canonical endomorphism of `A(E) ⊂ Â(E)` absorbs every charge transporter `u ∈ Â(E)`. A one-element basis replaces the expansion of `u` in charged
intertwiners, and so replaces the sectors. Inner continuity and irreducibility come from `circle-net-consequences`. The scalar case is §3.1.3, so let every arc algebra contain isometries as in §3.1.2.

Notation: `I, C, J, …` bounded arcs, `B(I,C) = A(I) ∨ A(C)`, `Â(I,C)` its dual, `E = E_{I,C}` from P, for `cl I ∩ cl C = ∅`.

**Lemma L.** Let `P₁ ⊂ P` and `Q₁ ⊂ Q` be arcs of the circle with `cl P ∩ cl Q = ∅`. If `x ∈ A(P) ∨ A(Q)` commutes with `A(K)` for all arcs `K ⊂ P∖P₁` and `K ⊂ Q∖Q₁`, then `x ∈ A(P₁) ∨ A(Q₁)`.
*Proof.* Take `W` for `(P, Q)`. Then `WxW* ∈ A(P) ⊗̄ A(Q)` commutes with `A(P)' ⊗ 1` and with `A(K) ⊗ 1`, `K ⊂ P∖P₁`. Together these generate `A(P₁)' ⊗ 1`, because `A(P₁)' = A(P₁')` is generated by the arcs that miss the end points of
`P`, and these lie in `P'` or in `P∖P₁`. The same holds for `Q`. By the commutation theorem (`tensor-commutation`, verified) `WxW* ∈ A(P₁) ⊗̄ A(Q₁)`. ∎

1. **Basis.** There is `m ∈ Â(I,C)` with `E(m*m) = 1` and `x = m E(m*x)` for all `x ∈ Â(I,C)`.
   By P, `E` is faithful. By Zorn take a maximal family `(m_j)` that contains `m₁ = 1` with `E(m_i*m_j) = δ_ij p_j`, `p_j ≠ 0` projections of `B`. It is countable since `H` is separable. For `x ∈ Â` put
   `b_j = E(m_j*x)`. By P a finite sum satisfies `|∑ m_j b_j|² ≤ c⁻¹ ∑ b_j*b_j`, and `∑ b_j*b_j ≤ E(x*x)`, so `∑ m_j b_j` converges strongly. If `y = x − ∑ m_j b_j ≠ 0`, then `E(m_j*y) = 0` for all `j`, and
   `y f(E(y*y))` with `f(t) = t^{-1/2}` for `t ≥ ε` and `0` below can be added to the family. So `x = ∑ m_j E(m_j*x)`. Let `m₀ = ∑ m_j s_j*` with isometries `s_j ∈ B` (it converges for the same reason). Then
   `m₀ E(m₀*x) = x` and `E(m₀*m₀) = p = ∑ s_j p_j s_j* ≥ s₁s₁*`. So `p` is equivalent to 1 in `B` (Schröder-Bernstein), `p = VV*`, `V*V = 1`, and `m = m₀V`. This is also Frank p. 2.
2. **`E` is unique** [Lean, given `B' ∩ Â = ℂ`]. For another expectation `F` put `h = F(m)m*`. Then `F = E(h·)`, `h` commutes with `B`, so `h` is a scalar, and it is 1.
3. **`γ(a) = E(m*am)`** is a normal unital *-homomorphism `Â → B`, and `w = E(m*) ∈ B` is an isometry with `γ(b)w = wb` for `b ∈ B` [Lean, except normality, which is clear].
4. **Growth.** Let `I ⊂ J`, `C ⊂ D`, `cl J ∩ cl D = ∅`. Then `Â(I,C) ⊂ Â(J,D)`, `E_{J,D} = E_{I,C}` on `Â(I,C)`, and a basis of the small pair is one of the large pair.
   For `x ∈ Â(I,C)`, `E_{J,D}(x)` commutes with `A(K)`, `K ⊂ J∖I` or `D∖C`, since `x` does. By Lemma L it lies in `B(I,C)`, and step 2 applies. Next, `Â(J,D)` is generated by `Â(I,C)` and these `A(K)`: this is
   Lemma L for the gaps, applied to the commutants. The two sets commute, so by Kaplansky it is enough to check `m E(m*x₀k) = m E(m*x₀)k = x₀k`.
   Two bases of one pair satisfy `m₂ = m₁v` with the unitary `v = E(m₁*m₂) ∈ B` [Lean].
5. **A decoupled representation.** Fix `I`, and `C` to the right of `I`. Let `Φ : B(I,C) → A(I) ⊗̄ A(C)`, `ab ↦ a ⊗ b`, be conjugation by `W`. There is a unique locally normal representation `π` of the bounded arcs on `H ⊗ H` with
   `π(a) = Φ(γ(a))` for `a ∈ A(I)` and `π(y) = y ⊗ 1` for `y ∈ A(K)`, `K ∩ I = ∅`.
   If `J ⊃ I` and `cl J ∩ cl C = ∅`, take `π_J = Φ_J ∘ γ_J` with the same `m`, where `Φ_J` belongs to `(J,C)` and extends `Φ` (both are normal and send `ab` to `a ⊗ b`): `γ_J(y) = E(m*my) = y` for `y ∈ A(K)`, `K ⊂ J∖I`. If `J ⊃ I` meets `cl C`, do this for an arc `C₂` to the right of `J` and a basis `m₂` of `(I,C₂)`, and call the result
   `π²_J`. Both `m, m₂` are bases of `(I,C₃)` for a bounded `C₃ ⊃ C ∪ C₂` to the right of `I`, so `m₂ = mv` with `v ∈ B(I,C₃)`. Then `π_J = Ad Φ₃(v) ∘ π²_J` has the right values, because `Φ₃(v) ∈ A(I) ⊗̄ A(C₃)` commutes with every `y ⊗ 1`.
   Since `A(J)` is generated by `A(I)` and the `A(K)`, `K ⊂ J∖I`, these are unique and compatible.
6. **It does not depend on `I`.** For a second arc `L` take `Ĩ ⊃ I ∪ L` and `C` to the right of `Ĩ`. A basis of `(I,C)` and one of `(L,C)` are bases of `(Ĩ,C)` and differ by a unitary of `B(Ĩ,C)`, whose image under `Φ` commutes
   with `y ⊗ 1` for `K ∩ Ĩ = ∅`. So `π^I ≅ π^L`. With isometries `s_n ∈ A(L)` and an orthonormal basis `(e_n)` of `H`, `Z_L ξ = ∑ s_n*ξ ⊗ e_n` is a unitary `H → H ⊗ H` with `Z_L y = (y ⊗ 1) Z_L` for `K ∩ L = ∅`.
   So `η_L = Z_L* π^L(·) Z_L` is localised in `L` (its `endo` by line duality), and all `η_L` are equivalent, so each is transportable.
7. **Absorption.** Let `ρ` be localised in `I` and transportable, `C` to the right of `I`, `ρ'` localised in `C` and `uρ(a) = ρ'(a)u`. Then `u ∈ Â(I,C)`, and `uρ(a) = au` for `a ∈ A(I)`. With `Q = Φ(γ(u))`, `π(ρ(a)) = Q*π(a)Q`
   for `a ∈ A(I)`, and also for `a ∈ A(K)`, `K ∩ I = ∅`, where `ρ(a) = a` and `Q` commutes with `a ⊗ 1`. For a unit vector `e` put `T₁ξ = Q*Φ(w)(ξ ⊗ e)`. By step 3, `π(ρ(a))T₁ = T₁a` on these algebras, so for all local `a`.
8. **The order.** Choose `L` with `L ∩ I = ∅`. Then `ρη_L = η_Lρ` on local algebras: they agree on `A(I)`, on `A(L)` and on arcs that miss both, and these generate (`arc-generation.off_finite`). Move `T₁` by the unitary `π^I ≅ π^L`
   and by `Z_L*` to an isometry `T` with `η_L(ρ(a))T = Ta`. So `ρ(η_L(a))T = Ta`. ∎

**Tests of the claim.** Trivial net: `γ = id`, `m = 1`. Index 1: `Â = B`, `m = 1`, `π(a) = a ⊗ 1`, `η_L = ∑ s_n(·)s_n*`. This contains the identity, as it must.
Rational nets: by KLM Theorem 33, p. 24, the inclusion is the Longo-Rehren inclusion of the sectors, with `γ|A(E) ≅ ⊕ ρ_i ⊗ ρ̄_i`, so on `A(I)` `π` is `⊕ ρ_i`, each with infinite multiplicity. This absorbs every `ρ`, as claimed. `U(1)`-current net: its index is infinite, so there is no `E` with a bound and
no `m`, and the claim says nothing; it must not, since charge cancellation fails there, for a direct integral of charges (`audits/2026-12-22-hypotheses-on-a-known-net.md` §15).

**What already exists**: `tensor-commutation`, `line-interval-duality`, `circle-net-consequences`, `arc-generation`, `split-arc-algebras`, `normal-extension`, the output `line` of `short-arc-extension` (family to representation) and Kaplansky density are
verified; `isLocalisedIn_conj` and `mem_algebras_of_line` exist as private lemmas of `rigidity-from-charge-cancellation`.

**A split into modules**: (i) `expectation-basis`: steps 1 to 3; (ii) `two-interval-growth`: §3.1.1, §3.1.4, Lemma L, step 4; (iii) `decoupled-representation`: steps 5 and 6; (iv) `rigidity-from-finite-index`: steps 7 and 8 and the scalar case.
None qualifies for a waived review, since there is no upstream row.

## 4. A net that satisfies the full hypothesis

**Ising, `Vir_{1/2}`**, and every `Vir_c` with `c < 1`.

- The star's other fields: `audits/2026-12-22-hypotheses-on-a-known-net.md` (on paper, reviewed by Sol).
- Finite index: Kawahigashi-Longo, arXiv:math-ph/0201015v3, Corollary 3.4, p. 15 (img) [read]: "The Virasoro net on the circle Vir_c with central charge c < 1 is completely rational." Complete rationality there includes, p. 2, "Finiteness of the Jones index for the
  2-interval inclusion". The proof is by the coset net and a citation of Longo's paper on conformal subnets.
- The value for Ising: KLM p. 30 (img) [read]: "in the case of Ising model, we have A = B^{ℤ₂} as above (but with B twisted local, yet this does not alter our discussion), thus μ_A = 4". This is a remark, with no proof for twisted locality.

**Test of the new formulation.** `A(E)` and `Â(E)` are infinite-dimensional factors on a separable space (§1.2). If "Jones index" is read as KLM do, P is the definition. If it is read as Kosaki's, Choda-Hiai 1.1 gives P for a faithful normal `E` with
best constant `1/Index E`. For Ising the inclusion is irreducible, `E` is unique and `c = 1/4`. Our definition asks for every pair of bounded arcs. KLM Proposition 5 (a), p. 8 [read]: "The index [Â(E) : A(E)] is independent of E ∈ I₂." So P holds as defined.

**Negative control.** The `U(1)`-current net has infinite index (Bischoff, arXiv:1108.4889, p. 9, quoted in §15 of the same audit) and fails charge cancellation. So P separates nets.

## 5. Proposed statement

### 5.1 Definitions (elaborated in `scratch/bridge-rigid/Net.lean`)

```lean
/-- `E` is a normal conditional expectation of `M` onto `N`. -/
structure IsNormalExpectation (N M : Set (H →L[ℂ] H)) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop where
  mem : ∀ x ∈ M, E x ∈ N
  map_add : ∀ x ∈ M, ∀ y ∈ M, E (x + y) = E x + E y
  map_smul : ∀ z : ℂ, ∀ x ∈ M, E (z • x) = z • E x
  map_star : ∀ x ∈ M, E (star x) = star (E x)
  of_mem : ∀ b ∈ N, E b = b
  bimodule : ∀ b ∈ N, ∀ x ∈ M, ∀ c ∈ N, E (b * x * c) = b * E x * c
  normal : IsNormalOn M E
/-- Finite index, KLM p. 6. -/
def HasFiniteIndex (N M : Set (H →L[ℂ] H)) : Prop :=
  N ⊆ M ∧ ∃ E, IsNormalExpectation N M E ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ M, 0 ≤ x → c • x ≤ E x
def twoArcAlgebra (A : CircleNet H) (I₁ I₂ : ProperArc) : Set (H →L[ℂ] H) :=
  centralizer (centralizer (A.algebras I₁ ∪ A.algebras I₂))
def twoArcDual (A : CircleNet H) (I₁ I₂ : ProperArc) : Set (H →L[ℂ] H) :=
  centralizer (⋃ J : {J : ProperArc // J.IsBounded ∧ Disjoint (J : Set (OnePoint ℝ)) I₁ ∧
    Disjoint (J : Set (OnePoint ℝ)) I₂}, (A.algebras J.1 : Set (H →L[ℂ] H)))
/-- KLM Definition 8 (d). -/
def HasFiniteTwoIntervalIndex (A : CircleNet H) : Prop :=
  ∀ I₁ I₂ : ProperArc, I₁.IsBounded → I₂.IsBounded →
    Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))) →
    HasFiniteIndex (twoArcAlgebra A I₁ I₂) (twoArcDual A I₁ I₂)
```

Positivity of `E` is not a field: it follows from the bound. `N ⊆ M` is automatic for the net (`twoArcAlgebra_subset`, scratch).

### 5.2 Theorem K, the statement asked for

```lean
theorem theoremK (h₁ : KLMDecomposition H) (h₂ : KLMConjugates H) (A : LocalMobiusNet H)
    (hu : A.HasUniqueVacuum) (hA : IsCompletelyRational A.toCircleNet) :
    A.toCircleNet.HasChargeCancellation
```

Its proof is complete in the scratch file. `IsCompletelyRational` collects irreducible, Haag dual, strongly additive, split property and `HasFiniteTwoIntervalIndex`. The hypotheses are:

- `KLMDecomposition H`: for **every** `B : LocalMobiusNet H` with unique vacuum and `IsCompletelyRational`, every transportable `ρ` localised in `I` contains a `σ` with `IsFiniteSector σ I`. That is Corollary 39, weakened to one summand.
- `KLMConjugates H`: for every such `B` and every `σ` with `IsFiniteSector σ I` there is `η` with `IsFiniteSector η I` and an isometry `R` with `σ(η(a))R = Ra`. That is the converse half of the proof of Theorem 9 with `ρ̄ = jρj`.
- `IsFiniteSector σ I`: localised in `I`, transportable, irreducible, and `HasFiniteIndex (σ '' A(I)) A(I)`. KLM p. 28 (img): "By the index-statistics theorem [25] we have μ₁^ρ = d(ρ)²".

*True for all nets quantified over?* Yes, by KLM p. 10 ("conformal" there means Möbius covariant with positive energy and cyclic vacuum) and p. 11 (PCT automatic). N1 is excluded by `HasUniqueVacuum`, irreducibility and split. N2 satisfies both.
Add `[TopologicalSpace.SeparableSpace H]`, which costs us nothing. KLM derive it from PCT in Proposition 15, p. 14, but the disintegration behind Corollary 39 is stated for separable spaces.
*Silently equal to the conclusion?* Not equal, but close: conclusion = `h₂` after `h₁`, in ten lines. The theorem's use is that `HasFiniteTwoIntervalIndex` replaces `rigid`. It proves nothing beyond KLM, and the docstring should say so.

### 5.3 Theorem D, the statement recommended if route D passes review

```lean
theorem CircleNet.hasChargeCancellation_of_finiteIndex [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    (hs : A.HasSpatialSplit) (hi : HasFiniteTwoIntervalIndex A) : A.HasChargeCancellation
```

The statement elaborates (`TheoremD` in the scratch file). Every hypothesis except `hi` is a field of the star, and `SeparableSpace` is `heat-separability`. So the star could replace `rigid` by `HasFiniteTwoIntervalIndex` and assume the
index condition of the literature word for word, in the chiral and in the full case, with no theorem of KLM. The change of the star is the advisor's decision.

### 5.4 Proposed database entries

Definitions: `normal-expectation`, `finite-index` (KLM p. 6), `two-arc-algebra`, `two-arc-dual`, `circle-net-finite-two-interval-index` (KLM Definition 8 (d), p. 10). For route K also `circle-net-completely-rational`, `finite-sector`, `sector-containment`.
The note of `circle-net-haag-dual` says that two-interval duality "is not needed for L94 (ruling 11) and is not defined". That stays true: `Â` is a definition, not a duality.

| Truth | Source and locator | Quote | Needed for |
|---|---|---|---|
| `finite-index-pimsner-popa` | KLM p. 6, definition | "N ⊂ M has finite-index if the Pimsner-Popa inequality [38] holds" | the definition, both routes |
| `kosaki-index-pimsner-popa` | Choda-Hiai, Theorem 1.1, p. 464 | "for every E ∈ ℰ(M,N), (Index E)⁻¹ = max{λ ≥ 0 : E(x) ≥ λx, x ∈ M₊}" | only for matching other papers' index |
| `finite-index-expectation-normal` | Frank, arXiv:math/9809152v2, p. 1 (after Popa) | "they are automatically normal and faithful" | only for "our definition = KLM's" |
| `one-element-basis` | Frank, p. 2 | "there exists a single element m ∈ M such that every element x ∈ M can be represented as x = mE(m*x) and E(m*m) = 1_M" | route D, only if step 1 is not proved |

Route K uses the blessed `klm-sector-decomposition`, `klm-pct-sector-conjugates`, `klm-modular-pct`, `mobius-net-modular-structure`. Their statements stay. A note should say that the Lean hypotheses are their instances for Möbius nets with a unique vacuum.

### 5.5 What remains assumed

- **Route K**: finite two-interval index (the net); split, additive, Haag dual (the net, as before); Corollary 39 and the conjugates (KLM, for all such nets). KLM in turn use Guido-Longo for conjugates and an index theory that we do not see.
- **Route D**: finite two-interval index and the star's other fields. Nothing from the literature.
- **Neither** proves that a given net has finite index. For `Vir_c`, `c < 1`, it is cited (§4).

### 5.6 The full case, one paragraph

Route K needs modular PCT for the time-zero net, so the two light translations with positive generators of `modules/uniform-inverse/bridges.md` §3, which the star does not carry. Route D uses no PCT, no energy and no translations. If it stands, it covers the full case
with the same statement, and the light translations are not needed for `rigid`. It then has to be decided whether finite two-interval index of the time-zero net is what "completely rational" means for a full theory in L94. I did not look for a source, so this is open.

## 6. Repairs after the review

No blocker and no major. The orchestrator also went through §3.3 step by step and found no gap. For the modules:

1. Step 1. The family is countable because its members are nonzero and orthogonal for `φ(E(x*y))`, `φ` a faithful normal state of `B`, and the unit ball of `Â` is strongly second countable. The sums converge strongly by the bound on
   finite *tails*; for `m₀` the adjoint sums converge strongly too, which gives `E(m₀*m₀) = p`. Instead of Schröder-Bernstein: with `e = 1 − p`, `q = ∑ s₁ⁿ e s₁*ⁿ` and `V = s₁q + (1 − q)`, `V*V = 1` and `VV* = p`.
2. Lemma L and step 4. Cut `P₁'` at the end points of `P` by `arc-generation`. State `Â(I,C)' ∩ ⋂ A(K)' = Â(J,D)'` as a lemma, and the bounded density step on its own. The gap through `∞` is generated by its two rays, each ray by bounded arcs (inner continuity).
3. Step 5. `π` is unique on the union of the bounded `A(J)` only; elsewhere set it to 0.
4. Definition. `HasFiniteTwoIntervalIndex` is right as it is. `IsNormalExpectation` alone does not imply positivity (`x ↦ (2x₁₁ − x₂₂)1` on `M₂`), and arbitrary sets allow `N = M = ∅`. So the entry takes `VonNeumannAlgebra` parameters and has positivity as a field.
5. Automatic normality is Popa, Ann. Sci. ENS 32 (1999), Proposition 1.1, p. 745, read by the reviewer. It is needed only to say that our definition is KLM's.
6. The test on rational nets in §3.3 uses KLM Theorem 33, so it assumes complete rationality and modular PCT.

Used in route D: the bound (faithfulness, convergence), separability (countability, isometries, step 6), rotation covariance (inner continuity, scalar dichotomy), spatial split, Haag duality, strong additivity. Not used: the vacuum, energy, PCT, implementers.
