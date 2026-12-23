# Review of the plan "The split property from trace-class heat"

Independent reader, Claude Opus 5.6, 2026-12-23. Read: `audits/2026-12-23-split-from-trace-class-plan.md` (first in the version without
"Ω cyclic for N", then the corrected one, sha256 897623b6…), the definitions it uses, the three input interfaces, the paper
math-ph/0603083, and the seven statement files on `t3/split-from-trace-class` at 74747028. Nothing was built.

## Verdict: SOUND WITH REPAIRS

The target theorem and the spatial form follow from the argument, without modular theory and without Haag duality. I derived every step
again and found no gap that needs a new idea. One statement was false as first written (step 6, F1) and is already corrected.
One analytic step uses a uniqueness statement that does not cover its domain (step 2, F2), with a short local repair.
The seven Lean statements are true as stated and are what the proof gives.

| | Grade | Place | Finding | State |
|---|---|---|---|---|
| F1 | major | step 6 | Without "Ω cyclic for N" the abstract statement is false | repaired in plan and Lean statement |
| F2 | minor | step 2 | (*) is stated for half-plane and strip, the identity is needed on a half disc | open, repair below |
| F3 | minor | module table | `squeezed-heat` does not list `mobius-generators` or a uniqueness lemma | open, add inputs |
| F4 | nit | step 6(b) | one `d` for all terms of the sum, should be Σ (m′_i⊗n′_i)V d_i | open |
| F5 | nit | temperatures | Corollary 6.4 has ℓ > s₀, the plan says ℓ ≥ s₀ "in agreement" | open |
| F6 | nit | decision point 4 | `vacuum-pairing` also imports `mobius-generators` | open |

## (a) Step 3, the curve: correct

- Library matrices: ρ(θ) = (cos θ/2, sin θ/2; −sin θ/2, cos θ/2), so τ′(a) = ρ(π)τ(a)ρ(−π) = (1, 0; −a, 1), which is −1/x ↦ −1/x + a.
  h(c,ℓ) = (1+c/ℓ, c; 1/ℓ, 1) sends 0 to c and ∞ to c+ℓ, increasing on ℝ₊.
- λ(t)τ(a)λ(−t) = τ(e^t a). From λ(t)ρ(π) = ρ(π)λ(−t): λ(t)τ′(a)λ(−t) = τ′(e^{−t}a). Hence S(t) = U(λ(t)kλ(−t)) in PSL(2,ℝ).
- For z = x+iy: Im(c e^z) = c e^x sin y and Im(−e^{−z}/ℓ) = e^{−x} sin(y)/ℓ. Both are ≥ 0 for 0 ≤ y ≤ π/2 and > 0 for y > 0.
- At z = t+iπ/2 the parameters are i e^t c_j and i e^{−t}/ℓ_j, so S(t+iπ/2) = U(λ(t))X₁X₂U(λ(−t)) with X_j = T(ic_j)T′(i/ℓ_j), in this order.
- Sign of the energy: E(z) = e^{inz} with n ≥ 0 is a contraction for Im z ≥ 0, the same half-plane as in `HasUpperExtension`. In
  ρ(2r) = τ(tan r/2)τ′(sin r)τ(tan r/2) all parameters have the sign of r, so the conventions agree. Numerically T(0.5i) and T′(0.5i) are contractions and
  T(−0.05i) is unbounded.

## (b) Step 4, the analysis: correct

- S(z)ξ is continuous up to both lines and holomorphic inside, as a product of strongly continuous, strongly holomorphic contractions.
  F is linear in S(z)aΩ. In G the map z ↦ z̄ and the antilinear slot cancel, so G is holomorphic. |F| ≤ ‖b*Ω‖‖aΩ‖, |G| ≤ ‖a*Ω‖‖bΩ‖.
- Contour: sinh(t ± iπ/2) = ±i cosh t, and in the closed strip sinh vanishes only at 0, where (Φ(z) − Φ(0))/sinh z is regular. The vertical sides are
  O(1/sinh R). This gives ∫[Φ(t+iπ/2) + Φ(t−iπ/2) − 2Φ(0)]dt/cosh t = 0, and ∫dt/cosh t = π gives the factor 1/2π. The weight has total mass one.

## (c) Step 4, locality and geometry: correct

- F(t) = ⟨b*Ω, U(g)aΩ⟩ = ⟨Ω, b a_tΩ⟩ and G(t) = ⟨a_t*Ω, bΩ⟩ = ⟨Ω, a_t bΩ⟩, with a_t = U(g)aU(g)* ∈ A(gℝ₊) ⊆ A(ℝ₊) and b ∈ A(ℝ₊)′. They agree for every
  a ∈ A(ℝ₊) and b ∈ A(ℝ₊)′. Only covariance and isotony are used here, not locality of the net.
- For a ∈ A(J), b ∈ A(I)′ one applies this to a₀ = U(gk)*aU(gk) ∈ A(ℝ₊) and b₀ = U(g)*bU(g) ∈ A(ℝ₊)′: F(0) = ⟨Ω, baΩ⟩ = ⟨Ω, abΩ⟩.
- Upper line: Σ_n⟨q_n, aΩ⟩⟨Ω, bp_n⟩ = ⟨χ₁,(a⊗b)χ₂⟩. Lower line: Σ_n⟨Ω, aq_n⟩⟨p_n, bΩ⟩ = ⟨χ₂,(a⊗b)χ₁⟩. The vectors p_n and q_n of the plan are right, and
  ‖χ₁‖² = ½‖X₂‖²_HS, ‖χ₂‖² = ½‖X₁‖²_HS.
- J = gkℝ₊: the closure of g⁻¹J misses 0 and ∞, so g⁻¹J = (c,d) with 0 < c < d < ∞. The two choices exist as described.
- Lean: a countable index needs no separability of H. By summability only countably many X₁e_n are not 0, and the other terms drop out.

## (d) Steps 5, 6 and 7

**Step 5 is correct.** ĝ(s) is in K ⊕ ℓ²(𝓛) because C_nρ(s)η = σ(s)C_nη and σ(s) is bounded. 𝒢 is invariant under the action, and by the involution also under the
adjoints, so p, p*, |p|, B and |B| are compatible with it. The relation y_n = 2ⁿC_n x is closed, so it holds on 𝒢, and p is injective. Then |p| is injective and
self-adjoint, has dense range, and V extends. ‖B‖² ≤ Σ4^{−n}. Without the involution the step would fail at p*p. The unit is needed for Bĝ(1) = χ.

**6(a) is correct.** ‖rΩ‖² = 2Re⟨rχ₁,rχ₂⟩ = ½(‖r(χ₁+χ₂)‖² − ‖r(χ₁−χ₂)‖²) ≤ ‖rχ‖², so D is well defined. The closure of {rχ} reduces the action, so D
extended by 0 intertwines. The density holds for every measure μ, also one that is not σ-finite: simple functions with support of finite measure are dense in L².

**F1 (major, repaired). 6(b) needs Ω cyclic for N.** V′ is defined on the span of aΩ⊗bΩ, whose closure is H ⊗ closure(NΩ).
The first version did not ask for this, and its abstract statement is false. Counterexample: H = ℂ²⊗ℂ², M = M₂(ℂ)⊗1, N = ℂ1, Ω maximally entangled. M and N are
factors, Ω is cyclic for M, for M′ = 1⊗M₂(ℂ), for N′ = B(H) and for (M∪N)′ = M′. (1) holds with one point of mass one and χ₁ = χ₂ = Ω⊗Ω/√2, since b is a scalar.
A unitary from ℂ⁴ onto ℂ¹⁶ does not exist. I found this before the correction arrived. With the added hypothesis the step is right. Step 7 supplies it:
N = A(I)′ ⊇ A(I^c) by locality, and Ω is cyclic for A(I^c).

**The rest of 6(b) is correct.** Q commutes with M⊗1, M′⊗1, 1⊗N, 1⊗N′ (all four sets are closed under *). The slices are in M′ ∩ M″ = ℂ, so Q = 1⊗d, and then
d ∈ N′ ∩ N″ = ℂ. V ≠ 0 gives Q = 1.
**F4 (nit).** Since (m′⊗n′)VH is in the closure of {(m′⊗n′)VdΩ}, the span of these vectors is dense. Its elements are Σ_i(m′_i⊗n′_i)Vd_iΩ with a different d_i in every
term. The operators still intertwine. The formula in the plan has a single d.

**6(c) is correct.** With 𝒲 = (1−VV*)(H⊗H) the spaces Rⁿ𝒲 are mutually orthogonal, because R(H⊗H) ⊆ VH = 𝒲^⊥. So Rq + (1−q) has range R𝒵 ⊕ 𝒵^⊥ = 𝒲^⊥ = VH.

**Step 7 is correct.** M′ ⊇ A(J^c), N′ = A(I)″ = A(I), (M∪N)′ = A(J)′ ∩ A(I) ⊇ A(L). The commutant of a factor is a factor. F = {T : WTW* = c⊗1 for some c} is
`IsTypeIFactor` with K₁ = K₂ = H, in the universe of H. a ∈ A(J) gives WaW* = a⊗1 (take b = 1). F commutes with N, so F ≤ A(I). This is `HasSplitProperty` with its
order of the arcs. For `HasSpatialSplit`: closure(I₁) ∩ closure(I₂) = ∅ is the same as closure(I₁) ⊆ interior(I₂ᶜ), which is `I₁.CompactlyInside I₂.compl`.

## (e) Step 2: correct, with F2 and F3

- Matrix identity: with p = tan(r/2), s = sin r one has ps = 1 − cos r and p(1 + cos r) = sin r. So τ(p)τ′(s)τ(p) = (cos r, sin r; −sin r, cos r) = ρ(2r).
- r = iσ gives α = tanh(σ/2), β = sinh σ and E(2iσ) = e^{−2σn} on weight n. T(iα)* = T(−conj(iα)) = T(iα), the same for T′. So Tr Z*Z = Σ dim·e^{−2σn} < ∞.
- α and β/2 tend to 0 with σ, so small σ is enough for all p, q > 0. The remaining factors have parameters i(p−α), i(q−β/2) in the closed half-plane.
  Hilbert–Schmidt is closed under adjoints, so both orders hold.

**F2 (minor).** The plan gets E(2iσ) = T(iα)T′(iβ)T(iα) "by (*)", but (*) speaks of functions on the whole half-plane, or on a strip and 0 on a whole line. Here
the function lives on a half disc and is 0 on the diameter: for |Re r| > π/2 the parameter sin r leaves the upper half-plane. The library theorem
`Complex.eq_zero_of_forall_abs_lt_of_nonneg_im` also asks for the whole half-plane.
*Repair.* State it for the half disc: g continuous on {|z| ≤ ε, Im z ≥ 0}, holomorphic inside, 0 on (−ε, ε), then g(iy) = 0 for 0 < y < ε. The private lemmas
`norm_mul_exp_le` and `eq_zero_on_axis` of `ForMathlib/UpperHalfPlaneUniqueness.lean` use only that half disc, so their proof carries over. The conclusion on the
imaginary axis is exactly what step 2 needs. Take ε < π/2.

**F3 (minor).** `squeezed-heat` uses λ(t)T′(z)λ(−t) = T′(e^{−t}z), hence `mobius-generators.dilate_half_turn`, and the uniqueness of F2. The table lists neither.
**F6 (nit).** Decision point 4 names only two modules that import the G14 modules. `vacuum-pairing` is a third.

## (f) Step 1: correct

- For s ≥ 0, f(s) = ω(zα_s(z)) = ω(α_s(z)z) = conj f(s). For s < 0, f(s) = conj f(−s) = f(−s) is real too. So f is real on all of ℝ.
- τ′(−a), a ≥ 0, is x ↦ x/(1+ax) and sends ℝ₊ into itself (`conj_translate_le`). The function s ↦ ⟨zΩ, U(τ′(s))zΩ⟩ has the upper extension. It is real for s ≤ 0
  and by conjugation for s ≥ 0. The direction does not matter, because reality is used on the whole line.
- The stabiliser of zΩ contains τ(a) and τ′(a) for all real a, so `generate` applies. Then `HasUniqueVacuum`, the separating vacuum, and `transitive` for other arcs.

## (g) Tests

- **Diagonal net on ℂ²**, Ω = (1,1)/√2, U = 1. Step 1 does not apply, since the vacuum is not unique. Steps 2 to 4: S = 1, F = G constant, (1) holds. 6(a): Σ_i e_i⊗e_i/√2 is a
  possible ξ and V is e_i ↦ e_i⊗e_i. 6(b): the span is that of e₁⊗e₁, e₂⊗e₂, so Q ≠ 1. The slices are diagonal and not scalar, so it fails exactly where
  factoriality is used. The conclusion is false there: F would be a factor with diagonal ≤ F ≤ diagonal.
- **Net on ℂ**: all steps hold, W : ℂ → ℂ⊗ℂ.
- **Unique vacuum and no factors**: impossible for a `LocalMobiusNet`. Step 1 uses only its axioms and `reeh-schlieder`.
- **Finite dimension ≥ 2 in step 6**: the hypotheses force N = M′ and then dim H = 1, so there is no conflict with dim H < dim H⊗H.

## (h) The constant: correct

- x = (a, ib; −ic, d), x x̄⁻¹ has trace 2(ad+bc) = 2cosh s, so sinh²(s/2) = bc. J = (b/d, a/c) has the form (α/(1+αα′), 1/α′) with α = ab, α′ = c/a, αα′ = bc.
  This is the ℓ′ of section 3.2 and appendix 9.1 of the paper. Prop. 9.1, ℓ′ = sinh(ℓ/2), gives s = ℓ(I,J), and the trace norm is (3.1).
- **F5 (nit).** Corollary 6.4 is stated for ℓ > s₀. The estimate (3.1) also covers equality, so the claim of the plan is slightly stronger than the corollary. Say so.

## The seven Lean statements

| File | Check |
|---|---|
| `TwoSidedStrip` | Both true. Bounds are on the closed strips, integrand and weight as in step 4 |
| `ArcAlgebraFactor` | True, is step 1. H ≠ 0 because the vacuum has norm 1 |
| `SqueezedHeat` | True. k, S, the upper line and both Hilbert–Schmidt sums agree with step 3. Also for H = 0 and finite dimension (then U = 1). The universe of the index type is free, so it can be that of H |
| `VectorStateTransport` | Both true for every monoid with involution, any two universes, and K = 0 or L = 0 |
| `SplitOfCommutingFactors` | True with `hΩN`, false without. ‖Ω‖ = 1 is not asked and not needed. If Ω = 0, density gives H = 0 and W exists. μ is arbitrary, which is fine |
| `VacuumPairing` | True, uniqueness of the vacuum rightly not assumed. For finite dim H fill up with zeros in n |
| `SplitFromTraceClass` | Both are the targets, with the library definitions |

## Numerical checks

Own scripts, outside the repository: the representation of weight 1 in the disc model with the library matrices, 260 basis vectors.
- Matrix identities of steps 2 and 3 at complex parameters: error below 10⁻¹⁵. The implemented unitaries move real test functions covariantly, error below 10⁻¹⁴.
- Step 2: E(2iσ) = T(iα)T′(iβ)T(iα) for σ = 0.6, error below 10⁻¹⁵. ‖Z‖²_HS = Tr e^{−2σL₀} = 0.431012760693. The product of truncated matrices is off by 10⁻⁴, and the
  error falls with the size of the matrices. The matrix of the product element agrees to 13 digits.
- Step 4 from field vectors with supports in ℝ₊ and in its complement: F(t) = G(t), and the average gives F(0) to 7 digits. With overlapping supports F(0) ≠ G(0), as it must be.
- (h): the singular values of X₁X₂ are e^{−ℓn}, n = 1, 2, 3, 4, with sinh(ℓ/2) = √(bc), to 8 digits.

These test signs, order and constants in one representation. They do not test steps 5 and 6, which I checked only by hand.
