# G15. The split property from trace-class heat: plan

Orchestrator *law*, Claude Opus 5.6, 2026-12-23. A study with a proof on paper. Read by the advisor and by an independent reader (Claude Opus 5.6, xhigh):
SOUND WITH REPAIRS, `audits/2026-12-23-split-plan-review.md`. The repairs are in this version. Nothing is verified in Lean.

**Result.** The target has a complete proof on paper with bounded operators only. It uses no modular theory, no Haag duality and no strong
additivity, so it does not wait for `mobius-net-haag-duality`. From G14 it takes `positive-translations` and `mobius-generators`.

> **Target.** `LocalMobiusNet.hasSplitProperty (A : LocalMobiusNet H) (hA : A.HasUniqueVacuum) (hh : HasTraceClassRotationHeat A.U) :
> A.toCircleNet.HasSplitProperty`
>
> **Second output.** Under the same hypotheses `A.toCircleNet.HasSpatialSplit`. Today this takes the split property, strong additivity and
> Haag duality (`spatial-split-from-split-property`).

## Answers to the four questions

1. No nuclearity statement in the form of the literature is needed. What is needed is that ⟨Ω, abΩ⟩ is given by two vectors of an amplification of
   H ⊗ H. Steps 3 and 4 give this directly from the trace. The type I factor comes from a unitary W : H → H ⊗ H with W ab W* = a ⊗ b, step 6.
2. From G14: `positive-translations.main` and `mobius-generators`. From G5: `reeh-schlieder`. Not needed: `modularUnitary`, one-particle duality.
   The holomorphic extension of the representation is needed only along one curve, which is a product of four translation-type factors.
3. Yes. With trace class at every temperature the constants play no role. Any small temperature will do in step 2.
4. Seven modules, below. The smallest useful result if the plan stops half way: `arc-algebra-factor` (step 1), which stands alone.

## Sources read

- Buchholz, D'Antoni and Longo, math-ph/0603083v2, §§5 and 6: Props 5.1 to 5.3, 6.1, 6.2, Cor. 6.4. Their route is: trace class, then
  Δ^{1/4} of the larger arc times Δ^{-1/4} of the smaller one is trace class, then a ↦ Δ^{1/4}aΩ is nuclear, then split because one algebra is a
  factor. The idea of comparing the two arcs by a curve in the complexified group is theirs. Here Δ^{iλ} is replaced by the dilations themselves, and the
  bound on Δ^{1/4}aΩ by locality and an average over two lines.
- I have not searched the literature for the argument below. It is a direct proof, and nothing is said about novelty.

## Notation

λ(t) dilation by e^t, τ(a) translation, τ′(a) = ρ(π)τ(a)ρ(−π) with ρ(θ) the rotations: τ′(a) maps −1/x to −1/x + a. All in PSL(2,ℝ).
ℝ₊ = (0,∞), T and T′ the contractive extensions of a ↦ U(τ(a)), U(τ′(a)) to the closed upper half-plane (`positive-translations`).
h(c,ℓ) = τ(c)τ′(−1/ℓ) for c, ℓ > 0. It maps ℝ₊ onto (c, c+ℓ).
Uniqueness (*): a bounded function that is continuous on the closed upper half-plane, holomorphic inside and 0 on ℝ is 0. The same for a strip
with 0 on one of its lines, and for a half disc {|z| ≤ ε, Im z ≥ 0} with 0 on its diameter. Identities between extensions follow from the identities on ℝ in this way:
T(z+w) = T(z)T(w), T(z)* = T(−z̄), U(λ(t))T(z)U(λ(−t)) = T(e^t z), U(λ(t))T′(z)U(λ(−t)) = T′(e^{−t}z).

## The proof

**1. Arc algebras are factors.** *This is the only place where uniqueness of the vacuum is used.*
Let z = z* ∈ A(ℝ₊) ∩ A(ℝ₊)′ and f(s) = ⟨zΩ, U(τ(s))zΩ⟩. For s ≥ 0, α_s(z) = U(τ(s))zU(τ(s))* lies in A((s,∞)) ⊆ A(ℝ₊), so it commutes with z and
f(s) = ω(z α_s(z)) = ω(α_s(z) z) = conj f(s). Since conj f(s) = f(−s), f is real on ℝ. It has a bounded extension to the upper half-plane, so it is
constant (reflection and Liouville). Hence ‖U(τ(s))zΩ − zΩ‖² = 2f(0) − 2f(s) = 0. The maps τ′(−a), a ≥ 0, also send ℝ₊ into itself, so in the same way
zΩ is fixed by all τ′(a). These two families generate the group, so zΩ is invariant, zΩ = cΩ, and z = c because Ω separates A(ℝ₊). The general z
follows by real and imaginary parts, the general arc by covariance.

**2. A product of two heats is Hilbert–Schmidt.** For real |r| < π in SL(2,ℝ)

    ρ(2r) = τ(tan(r/2)) τ′(sin r) τ(tan(r/2)).

For r in a small half disc over 0 all three parameters lie in the upper half-plane. Let E(z) be the operator with E(z) = e^{inz} on the vectors of weight n.
By (*) for the half disc, E(2iσ) = T(iα)T′(iβ)T(iα) for small σ > 0, with α = tanh(σ/2) and β = sinh σ. The left side is e^{−2σL₀}, which is trace class. T(iα) and
T′(iβ/2) are self-adjoint, so the right side is Z*Z with Z = T′(iβ/2)T(iα), and Z is Hilbert–Schmidt. For any p, q > 0 take σ with α ≤ p and β/2 ≤ q. Then
T′(iq)T(ip) = T′(i(q−β/2)) Z T(i(p−α)) is Hilbert–Schmidt, and so is its adjoint T(ip)T′(iq).

**3. The curve.** Let k = h(c₁,ℓ₁)h(c₂,ℓ₂). For 0 ≤ Im z ≤ π/2 put

    S(z) = T(c₁e^z) T′(−e^{−z}/ℓ₁) T(c₂e^z) T′(−e^{−z}/ℓ₂).

All parameters lie in the closed upper half-plane, and in the open one if Im z > 0. So S is a contraction, S(z)ξ is continuous, and holomorphic inside.
S(t) = U(λ(t)kλ(−t)) for real t. By the covariance under dilations

    S(t + iπ/2) = U(λ(t)) X₁X₂ U(λ(−t)),   X_j = T(ic_j) T′(i/ℓ_j),

and X₁, X₂ are Hilbert–Schmidt by step 2. Neither depends on t. This is where a direct use of the rotations fails: there the
analogous line touches the real axis, and the trace is not bounded along it.

**4. The average.** Let a ∈ A(ℝ₊), b ∈ A(ℝ₊)′. Put F(z) = ⟨b*Ω, S(z)aΩ⟩ for 0 ≤ Im z ≤ π/2 and G(z) = ⟨S(z̄)a*Ω, bΩ⟩ for −π/2 ≤ Im z ≤ 0. Both are
bounded, continuous, and holomorphic inside. For real t the maps λ(−t), k, λ(t) send ℝ₊ into itself, so a_t = U(g)aU(g)*, g = λ(t)kλ(−t), lies in A(ℝ₊) and
commutes with b. Hence F(t) = ⟨Ω, b a_t Ω⟩ = ⟨Ω, a_t b Ω⟩ = G(t). So F and G are together one bounded holomorphic function on |Im z| < π/2 (Morera), and

    ⟨Ω, b U(k)aΩ⟩ = (1/2π) ∫ [F(t + iπ/2) + G(t − iπ/2)] dt / cosh t.

Proof of the last formula: Cauchy's theorem for (F(z) − F(0))/sinh z on the rectangles |Re z| ≤ R, and ∫ dt/cosh t = π.
Let J lie compactly inside I. Choose g with gℝ₊ = I. Then g⁻¹J = (c,d) with 0 < c < d < ∞. Choose 0 < c₁ < c and ℓ₁ with c₁+ℓ₁ > d; then
h(c₁,ℓ₁)⁻¹g⁻¹J is again compactly inside ℝ₊ and equals h(c₂,ℓ₂)ℝ₊ for some c₂, ℓ₂ > 0. So J = gkℝ₊.
For a ∈ A(J), b ∈ A(I)′ insert an orthonormal basis (e_n) between X₁ and X₂, with the vectors

    p_n(t) = U(gλ(t))X₁e_n,   q_n(t) = U(gkλ(t))X₂*e_n,   Σ_n‖p_n(t)‖² and Σ_n‖q_n(t)‖² finite and independent of t.

With the measure μ = dt/(2π cosh t) times counting measure in n, 𝓛 = L²(μ; H ⊗ H), χ₁(t,n) = q_n(t) ⊗ Ω and χ₂(t,n) = Ω ⊗ p_n(t), this says

    ⟨Ω, abΩ⟩ = ⟨χ₁, (a ⊗ b)χ₂⟩ + ⟨χ₂, (a ⊗ b)χ₁⟩   for all a ∈ A(J), b ∈ A(I)′.      (1)

**5. Transport of a vector.** Let 𝓢 be a monoid with involution, represented on K by ρ and on 𝓛 by σ, let η ∈ K, and let χ ∈ 𝓛 lie in the closure of
{Cη : C : K → 𝓛 bounded, Cρ(s) = σ(s)C}. *Then there is ξ ∈ K with ⟨ξ, ρ(s)ξ⟩ = ⟨χ, σ(s)χ⟩ for all s.*
Proof. The set {Cη} is a linear space, so χ = Σ C_nη with Σ 4ⁿ‖C_nη‖² < ∞. Let 𝒢 be the closed span of the vectors ĝ(s) = (ρ(s)η, (2ⁿC_nρ(s)η)_n)
in K ⊕ ℓ²(𝓛). To see that they lie there: C_nρ(s)η = σ(s)C_nη. 𝒢 is invariant under all ρ(s) ⊕ σ(s)^∞. The projection p : 𝒢 → K is injective, because on 𝒢 the n-th
coordinate is 2ⁿC_n of the first. It intertwines, so |p| commutes with the action on 𝒢 and is injective, and |p|x ↦ px extends to an isometry
V : 𝒢 → K that intertwines. The map B(x,(y_n)) = Σ 2^{−n}y_n is bounded, intertwines, and Bĝ(1) = χ. Put ξ = V|B|ĝ(1). Then
⟨ξ, ρ(s)ξ⟩ = ⟨|B|ĝ(1), s|B|ĝ(1)⟩ = ⟨Bĝ(1), σ(s)Bĝ(1)⟩ = ⟨χ, σ(s)χ⟩. ∎
This replaces the theorem that a normal state of an algebra with a separating vector is a vector state, and the comparison of projections.

**6. The unitary.** Let M, N be commuting von Neumann algebras on H, both factors, Ω a unit vector cyclic for M, N, M′, N′ and (M ∪ N)′, with (1) for a ∈ M,
b ∈ N. *Then there is a unitary W : H → H ⊗ H with W ab W* = a ⊗ b for all a ∈ M, b ∈ N.* Here 𝓢 = M × N, with (a,b) acting by ab on H and by a ⊗ b on H ⊗ H and 𝓛.

(a) *An isometry V : H → H ⊗ H that intertwines.* For r = Σ x_i(a_i,b_i) write r also for its actions. By (1),
‖rΩ‖² = 2 Re⟨rχ₁, rχ₂⟩ ≤ ½‖r(χ₁+χ₂)‖². With χ = (χ₁+χ₂)/√2 there is a contraction D : 𝓛 → H with D rχ = rΩ, and D = 0 on the complement of the closure of
{rχ}. It intertwines because that subspace reduces the action. For u ∈ L²(μ) and c ∈ M′ ∪ N′ products, c = m′ ⊗ n′, the map x ↦ u·cx from H ⊗ H to 𝓛 intertwines, and
the vectors u·(m′Ω ⊗ n′Ω) span a dense subspace of 𝓛, since Ω is cyclic for M′ and N′. So χ is in the closure of {C(Ω⊗Ω)}, and Ω = Dχ in the closure of
{DC(Ω⊗Ω)}. Step 5 with K = H ⊗ H, η = Ω⊗Ω and Ω ∈ H in the place of χ gives ξ ∈ H ⊗ H with ⟨ξ, (a⊗b)ξ⟩ = ⟨Ω, abΩ⟩. Then abΩ ↦ (a⊗b)ξ extends to V.

(b) *An isometry V′ : H ⊗ H → H that intertwines.* Let Q be the projection onto the closed span of (m′⊗n′)VH, m′ ∈ M′, n′ ∈ N′. Q commutes with
m ⊗ 1, m′ ⊗ 1, 1 ⊗ n, 1 ⊗ n′. For y, y′ ∈ H the operator Q_{yy′} with ⟨x,Q_{yy′}x′⟩ = ⟨x⊗y, Q(x′⊗y′)⟩ commutes with M and M′, so it is a scalar, since M is a factor. So Q = 1 ⊗ d, and
d commutes with N and N′, so Q is a scalar. V ≠ 0, so Q = 1. Hence Ω⊗Ω is in the closure of {Σ (m′_i⊗n′_i) V d_iΩ : d_i ∈ (M∪N)′}, since Ω is cyclic for (M∪N)′. These
operators intertwine. Step 5 with K = H, η = Ω gives ξ′ ∈ H with ⟨ξ′, abξ′⟩ = ⟨Ω,aΩ⟩⟨Ω,bΩ⟩, and aΩ⊗bΩ ↦ abξ′ extends to V′, since Ω is cyclic for M and N.

(c) *Schröder–Bernstein.* R = VV′ is an isometry of H ⊗ H in the commutant. Let 𝒵 be the closed span of Rⁿ(1−VV*)(H⊗H), n ≥ 0, and q its projection. Then
Rq + (1−q) is an isometry of H ⊗ H onto VH in the commutant: 𝒵 is the orthogonal sum of (1−VV*)(H⊗H) and R𝒵. W is V followed by its inverse. ∎

**7. The net.** Let J lie compactly inside I, M = A(J), N = A(I)′. M and N are factors by step 1. Ω is cyclic for M, for N ⊇ A(I^c), for M′ ⊇ A(J^c), for N′ = A(I), and for
(M∪N)′ ⊇ A(L), where L is an arc in I disjoint from J (`reeh-schlieder`). (1) is step 4. So W exists. F = W*(B(H)⊗1)W is a type I factor and contains
A(J). It commutes with A(I)′, so F ⊆ A(I)″ = A(I). No duality is used. For the spatial form, let I₁, I₂ have disjoint closures. Then I₁ is compactly inside
I₂^c and A(I₂) ⊆ A(I₂^c)′, so the same W serves. ∎

## Where uniqueness of the vacuum enters

Only in step 1. Factoriality of A(I) is proved there from: isotony, locality of the net only through the separating vacuum (`reeh-schlieder`), covariance,
positive energy, and uniqueness of the invariant vector. Trace class is not used for it, and no literature truth.
Steps 2 to 5 and 6(a) hold without it. Test on the diagonal net on ℂ², Ω = (1,1)/√2: ω(ab) = ½(a₁b₁+a₂b₂) is of the form (1), V is e_i ↦ e_i⊗e_i, and it is isometric.
Step 6(b) fails: the span there is that of e₁⊗e₁ and e₂⊗e₂, since M = M′ is the diagonal algebra. That is the known counterexample.
There U = 1, so S(z) = 1, and the average formula of step 4 is the identity x = ½x + ½x: it holds, and the conclusion fails exactly at 6(b).

## Which temperatures are used

The Lean hypothesis is trace class at every temperature, and step 2 uses small ones. On paper one temperature with a distance suffices, and the constant is that of
the literature. Put k = (a b; c d) with ad − bc = 1. The element behind X₁X₂ is x = λ(iπ/2)kλ(−iπ/2), with matrix (a ib; −ic d). Since U(g)* corresponds to the inverse
of the complex conjugate matrix, X X* belongs to x x̄⁻¹, whose trace is 2(ad + bc). For X = U(u)e^{−sL₀}U(v) this trace is 2cosh s. So sinh²(s/2) = bc.
Buchholz, D'Antoni and Longo define ℓ′(ℝ₊, J) = √(αα′) for J = (α/(1+αα′), 1/α′) and prove ℓ′ = sinh(ℓ/2) (Prop. 9.1). Here J = kℝ₊ = (b/d, a/c), so αα′ = bc
and s = ℓ(I, J). So X is their operator Δ_I^{1/4}Δ_J^{−1/4} up to a unitary, with trace norm Tr e^{−ℓ(I,J)L₀}, their (3.1). Trace class at s₀ would give the split property for
ℓ(I,J) ≥ s₀. Their Corollary 6.4 is stated for ℓ > s₀, and (3.1) covers equality. This remark is a check of the constants and is not part of the plan. The factorisation into two Hilbert–Schmidt
operators avoids the polar form X = U(u)e^{−sL₀}U(v), which would have to be proved for the extended representation.

## Checks

Two scripts of about 40 lines, one minute of computing time, kept outside the repository.
- The matrix identities of steps 2 and 3 hold (at random complex parameters).
- The average formula of step 4, tested on F(z) = g_z′(x)^h/(y − g_z(x))^{2h}, the two-point functions of weight h = 1, 2, 3, for nine pairs of points, among
  them x and y very close to an endpoint: both sides agree to at least ten digits.
This tests the geometry and the formula, not the operator statements.

## Modules

| Module | Content | Inputs | Lean, estimate |
|---|---|---|---|
| `two-sided-strip` | step 4, analysis only: gluing along ℝ, average over two lines; a bounded function on the upper half-plane with real boundary values is constant | none | 300 lines |
| `arc-algebra-factor` | step 1 | `two-sided-strip`, `positive-translations`, `mobius-generators`, `reeh-schlieder` | 200 |
| `squeezed-heat` | steps 2 and 3: S(z), X₁, X₂ | `positive-translations`, `mobius-generators`, `rotation-weights`, uniqueness on a half disc (ForMathlib) | 500 |
| `vector-state-transport` | step 5 and 6(c), pure Hilbert space | none | 350 |
| `split-of-commuting-factors` | step 6 | `vector-state-transport` | 400 |
| `vacuum-pairing` | step 4 for the net, formula (1) | `two-sided-strip`, `squeezed-heat`, `mobius-generators` | 400 |
| `split-from-trace-class` | step 7, both outputs | the four above and `reeh-schlieder` | 200 |

Five of the seven can start at once: `two-sided-strip`, `squeezed-heat`, `vector-state-transport`, `split-of-commuting-factors` and `vacuum-pairing`
rest on each other only through their statements. No new definition is needed: every statement uses existing entries and Mathlib.

## Risks

- `squeezed-heat` is the longest. The identity (*) for operator functions needs strong holomorphy of products. Standard, but it has to be written.
- `vacuum-pairing`: the vectors in L²(μ; H⊗H) need measurability (orbits are continuous) and a countable index set for (e_n). The heat gives separability.
- `split-of-commuting-factors`: density of the vectors u·(m′Ω⊗n′Ω) in L²(μ; H⊗H).
- The hypothesis "Ω cyclic for N" in step 6 cannot be dropped: H = ℂ²⊗ℂ², M = M₂(ℂ)⊗1, N = ℂ1, Ω maximally entangled (review, F1).

## What it would give

With G14 the chiral theorem would ask of the net: unique vacuum, diffeomorphism covariance, strong additivity, finite two-interval index and
trace-class heat. Even without G14, the split property and the field `HasSpatialSplit` leave the list of hypotheses. The truth `trace-class-implies-split` would no longer be used by
`spatial-split-from-split-property` and the headline.

## Decision points for the advisor (all approved on 2026-12-23)

1. Go ahead with the seven modules as above? I recommend it.
2. Review: one fresh Opus reads this plan first, then each module gets its usual single review.
3. The second output `HasSpatialSplit` without strong additivity and Haag duality: a second output here (my proposal), with
   `spatial-split-from-split-property` left as it is, since it treats rotation covariant nets without Möbius symmetry.
4. `positive-translations` and `mobius-generators` should be merged early. `arc-algebra-factor`, `squeezed-heat` and `vacuum-pairing` import them.
