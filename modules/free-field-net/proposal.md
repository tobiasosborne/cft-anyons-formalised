# Non-trivial nets in Lean: design note

Design only. No module is opened, no database entry is written, nothing is to be built before the advisor's ruling.
Author: Claude Opus 5.6 (design worker of the tranche *examples*), 2026-12-22.

**State after the review and the rulings (evening of 2026-12-22).** Independent review: `audits/2026-12-22-ultralocal-net.md`, all claims true on paper, no blocker, no major.
- `spatial` has left the star altogether: the split and the local implementers do its work (module `pasted-criterion`, another route than §4). So §4, step 0 and step 3 of §7,
  §8 and `ReferenceVacuumCopyFamilies.lean` are superseded and kept as a record. Where this note says "the star", it means the star with `spatial`.
- The construction is approved. The modules are `exponential-vectors`, `exponential-algebra-rules`, `arc-projection-rules`, `ultralocal-net-exists`, `rotation-heat`, `type-one-rigidity`
  (first part) and `normal-representation-isometry` (§2.4 step 2). The definitions are public, in `db/definitions/examples.toml`: §3.2 was wrong that no database entry is needed.
  The interfaces, not `FreeFieldNet.lean`, have the statements that count.
- **Built and verified in Lean (2026-12-22).** Second part: `exponential-cells`, `bin-support-of-commuting`, `ultralocal-code`, `diffeo-unitaries`, `ultralocal-implementers`, `ultralocal-example`. The assembly is
  `exists_isRationalVacuumNet_code` in `Results/Nets/UltralocalExample.lean`.
- The example shows that the hypotheses are consistent on an infinite-dimensional space, with commuting local degrees of freedom. It has no covariance with positive rotation energy. It is not a conformal field theory.

Marks: **[paper]** proved in this note, read by the reviewer. **[lean]** proved in Lean in a scratch file. **[num]** computed. **[lit]** read at the source, with
locator. **[memory]** from memory, not checked. **[guess]** an estimate.

Drafts. The two Lean files are also in this directory; `scratch/` is ignored by git.

- `scratch/examples/FreeFieldNet.lean`: all statements of §3 elaborate. 32 declarations have `sorry`. Without `sorry`: `VacuumWordBases.code`,
  `HasSpatialArcFamilies.exists_equiv`, `criterion_of_families`. The milestone is assembled from the open statements.
- `scratch/examples/ReferenceVacuumCopyFamilies.lean`: the verified file of `reference-vacuum-copy` with the weaker hypothesis of §4. No `sorry`.
- `scratch/examples/fock_check.py`: the finite model of §2.6.

## 1. Summary

1. **Claims (a), (b), (c), (d) on the ultralocal Bose net are true** against the Lean forms [paper].
2. **(d) is simpler than claimed.** Take the stage space `𝒟 k = H`, the code `1`, the shift `R(1/n_k)` and the lift of `a` equal to `a`. The scaling isometries
   between the cells are not needed. What remains is a family of word bases of `H`. The reduction is proved [lean].
3. **`spatial` is stronger than the plan for the code needs.** It is used at one place, for a family on all proper arcs. The version for such families
   suffices: the verified file `reference-vacuum-copy` compiles with it after a change of one line in one proof [lean]. The ultralocal net satisfies the weaker version [paper].
   So it satisfies every field of `IsRationalVacuumNet` once `spatial` has the weaker form.
4. **The weaker version is no condition on a net with the other fields.** It follows from Haag duality, strong additivity, the split and separability [paper, with one
   literature theorem]. So "type III" can leave the star, as `tomita` will.
5. **`dynamics` alone restricts no net.** Every rotation group on a separable space that fixes `Ω` has a heat with all properties of `NetDynamics` [paper]. The field has content only
   when `X` is tied to the rotations or to the time evolution.
6. **Recommended order:** ruling on `spatial`; first milestone, about 1950 lines [guess]; the remaining fields, about 1200 more [guess]. No true chiral free field now: more than 15000 lines [guess].

## 2. The ultralocal Bose net

### 2.1 Setting

`τ(t) = circleTurnPoint t` has period 1, `τ(1/2) = ∞`. `K = L²(ℝ/ℤ)`. For an arc `I` let `P_I` be multiplication by the indicator of `τ⁻¹(I)` and `K_I` its range.
`(u_x f)(t) = f(t-x)`, so `u_x P_I u_x* = P_{I+x}`, where `I+x = mobiusRot(2πx)•I`, and `u_1 = 1`. `H` is a Hilbert space with vectors `e(f)`, `f ∈ K`, of dense span and `⟨e f, e g⟩ = exp⟨f,g⟩`. `Ω = e(0)`.
A unitary `u` of `K` gives a unitary `Γ(u)` with `Γ(u)e(f) = e(uf)`.

For a projection `P` on `K` let `H_P` be the closed span of `e(PK)`. The rule `e(f) ⊗ e(g) ↦ e(f+g)` preserves inner products on `PK × (1-P)K`, so it gives a unitary `U_P : H_P ⊗ H_{1-P} → H`.
Put `𝓑(P) = U_P (B(H_P) ⊗ 1) U_P*` and `A(I) = 𝓑(P_I)`. Then `𝓑(P)' = U_P(1 ⊗ B(H_{1-P}))U_P* = 𝓑(1-P)`.

For `f, g ∈ PK` let `θ_P(f,g) = U_P(|e f⟩⟨e g| ⊗ 1)U_P*`. On exponential vectors

    θ_P(f,g) e(h) = exp⟨g,h⟩ · e(f + (1-P)h).                                       (1)

These operators generate `𝓑(P)`, since the `e(f)` are total in `H_P`. From (1): `θ_P(f,g)* = θ_P(g,f)`, `Γ(u)θ_P(f,g)Γ(u)* = θ_{uPu*}(uf,ug)`, and
`θ_{P+Q}(f,g) = θ_P(Pf,Pg) θ_Q(Qf,Qg)` for `PQ = 0`.                                (2)

### 2.2 Claim (a): true [paper]

| Field or predicate | Proof |
|---|---|
| isotony, locality | for `PQ = 0` the operators (1) of `P` and `Q` commute; for `P ≤ Q` therefore `𝓑(P) ⊆ 𝓑(1-Q)' = 𝓑(Q)` |
| `IsHaagDual` | `I` and `I.compl` leave out two points, so `P_{I.compl} = 1 - P_I`. No orientation or case of ∞ enters |
| `IsStronglyAdditive` | `P_I = P_{I₁} + (1-P_{I₁})P_{I₂}` (a point is null, also ∞), (2) and monotonicity |
| `IsInnerContinuous` | arcs `J_n` increasing to `I`: `P_{J_n} → P_I` strongly, and `θ_{J_n}(P_{J_n}f, P_{J_n}g) → θ_I(f,g)` strongly on exponential vectors, with bounded norms |
| `IsIrreducible` | a commutant element lies in `A(I) ∩ A(I)'`, the centre of a type I factor |
| non-commutative | `K_I` is infinite-dimensional, so `A(I) ≅ B(H_I)` with `dim H_I = ∞` |
| `IsRotationCovariant` | `R(x) = Γ(u_x)`. Period 1, additive, `Ω` fixed. Covariant with the sign of the definition. Strongly continuous: `x ↦ u_x f` is continuous, `e` is continuous, `‖Γ(u)‖ = 1` |
| `NetDynamics` | `X = Γ(e^{-h})`, `h e_m = (\|m\|+1)e_m`. Diagonal in the occupation basis with eigenvalues `e^{-Σ n_m(\|m\|+1)}`. Hence `0 ≤ X ≤ 1`, injective, fixed space `ℂΩ` because `\|m\|+1 > 0`, `tr X^t = ∏_{m∈ℤ}(1-e^{-t(\|m\|+1)})⁻¹ < ∞` for all `t > 0`, and `X` commutes with `R(x)`, which is diagonal in the same basis |
| `HasSpatialSplit` | Let `I₁, I₂` have disjoint closures. The circle is connected, so it is not the union of the two closures, and the rest `Q` is open and not empty: `H = H₁ ⊗ H₂ ⊗ H_Q` with `dim H_Q = ∞`. Also `H = H₁ ⊗ H_{1'}` and `H = H₂ ⊗ H_{2'}`. Any unitary `H_Q ≅ H_{1'} ⊗ H_{2'}` (both separable, infinite-dimensional) gives `W` with `W(ab)W* = a ⊗ b` |
| `HasTomitaAt J`, all `J` | `A(J.compl) = B ⊗ 1`, and the commutant of `(B⊗1) ⊗ (B⊗1)` is `(1⊗B) ⊗ (1⊗B)` |
| `LocalImplementers` | `(u_g f)(gt)·√(g'(t)) = f(t)` in turns, `U_g = Γ(u_g)`. A true representation, so the phase is 1. `U_g A(I) U_g* = A(gI)`. If the moved points have closure in `I`, then `u_g = 1` on `K_{I.compl}`, so `U_g ∈ 𝓑(1-P_I)' = A(I)` |
| `IsProjectivelyContinuous` | below |

*Projective continuity along the families of the definition.* Let `h(s)`, `s ∈ S`, have lifts `F_s` that are smooth at every point of `S × ℝ`. A lift of `h(s)` differs from `F_s` by a constant integer, so `F_s' > 0`. The substitution `y = F_s(t)` gives for continuous `k, f`

    ⟨k, u_{h(s)} f⟩ = ∫₀¹ conj k(F_s(t)) · f(t) · √(∂_t F_s(t)) dt.

The integrand is continuous on `S × [0,1]`, and `[0,1]` is compact, so the integral is continuous in `s`. Continuous functions are dense and `‖u‖ = 1`, so this holds for all `k, f ∈ K`.
Then `⟨e k, U_{h(s)} e f⟩ = exp⟨k, u_{h(s)}f⟩` is continuous, and by density and `‖U‖ = 1` all matrix coefficients are. The absolute value of the definition is not even needed.

### 2.3 Claim (b): true [paper]

- `spatial` fails. `A(I) = B(H_I) ⊗ 1` on `H_I ⊗ H_{I'}` with `dim H_{I'} = ∞`. For a unitary `v : H_I → H` the map `a ⊗ 1 ↦ v a v*` is a normal unital representation on `H` with commutant `ℂ`.
  The commutant of the identity representation is `A(I)' ≠ ℂ`. So no unitary `V` exists, for any arc.
- `Ω = Ω_I ⊗ Ω_{I'}`. `A(I)Ω = H_I ⊗ Ω_{I'}` is not dense, and `(1-|Ω_I⟩⟨Ω_I|) ⊗ 1` kills `Ω`. So `HasCyclicSeparatingVacuum` fails for every arc.
- No positive-energy Möbius covariance with an invariant vector that is cyclic for the global algebra, **for any choice of vector**. The algebras of an irreducible net of that kind are of type III₁ or trivial
  [lit: Guido–Longo, arXiv:hep-th/9505059, Prop. 1.2 (i),(ii),(iv), pp. 5–6; for `Ω` also Prop. 1.1(a), p. 5]. So the net gives no `LocalMobiusNet`. It is Möbius covariant by `Γ(u_g)`, but the rotation energy has both signs.

### 2.4 Claim (c): true, and general [paper]

**Statement** (`hasLocalRigidity_of_leftFactor`). A net that is Haag dual, strongly additive and inner continuous, with a type I factor `A(I₀) = U(B(E) ⊗ 1)U*` for one bounded arc `I₀`, has local rigidity, with `ρ = η = id` and `R = 1`.

*Proof.* Let `π` be locally normal on the bounded arcs, with the criterion. Take the unitary `V` for `I₀` and `π'(a) = V*π(a)V`. Then `π' = id` on `A(J)` for bounded `J` disjoint from `I₀`.

1. *`π'(A(I₀)) ⊆ A(I₀)`.* For `a ∈ A(I₀)` and `b ∈ A(J)`, `J` as above, a bounded arc contains `I₀ ∪ J`, so `π'(a)b = π'(ab) = π'(ba) = bπ'(a)`.
   Strong additivity at the point ∞ of `I₀.compl` and inner continuity of the two half-lines show that these `A(J)` generate `A(I₀.compl)`. By Haag duality `π'(a) ∈ A(I₀.compl)' = A(I₀)`.
2. *An isometry `s ∈ A(I₀)` with `π'(a)s = sa` for `a ∈ A(I₀)`.* Read `A(I₀)` as `B(E)`. Fix a unit vector `ω ∈ E` and let `q = π'(|ω⟩⟨ω|)`. If `q = 0`, then `π'(|x⟩⟨x|) = π'(|x⟩⟨ω|) q π'(|ω⟩⟨x|) = 0` for all `x`,
   so `π'(1) = 0` by normality, a contradiction. Take a unit vector `ζ` in the range of `q` and put `s x = π'(|x⟩⟨ω|)ζ`. Then `⟨sx, sy⟩ = ⟨ζ, π'(|ω⟩⟨x|y⟩⟨ω|)ζ⟩ = ⟨x,y⟩` and `π'(a)sx = s(ax)`.
3. *All bounded arcs.* `s` commutes with `A(J)` for bounded `J` disjoint from `I₀`, so `π'(b)s = sb` there. Every bounded arc lies in a bounded arc `L ⊃ closure of I₀`. Strong additivity at the two end points of `I₀` shows that `A(L)` is generated by `A(I₀)` and two such `A(J)`.
   The relation passes to the generated `*`-algebra, and by Kaplansky and local normality to `A(L)`.
4. `S = Vs` has `S*S = 1` and `π(a)S = Sa` for `a` in every bounded arc. `id` is localised in every bounded arc and transportable (in the library). ∎

So `rigid` tests nothing about type III. For the ultralocal net it holds with trivial sectors.

### 2.5 Claim (d): true, in a simpler form [paper]; the reduction to word bases [lean]

`n_k = 2^k`, `𝒟 k = H`, `code k = 1`, `shift k = R(1/n_k)`, `lift I J h a k = a`, no layers, `pairOp = 1`. Isometry, shift law, summability, norm bound, adjoints and convergence are then trivial.
Universe: `H : Type`, and an index of a Hilbert basis is a set of vectors of `H`, so `β k : Type`. Countable because `H` is separable. What is left is a Hilbert basis `b_k` of `H` indexed by `ZMod n → β_k` with three properties.

*Construction.* Let `n = n_k`, `u = u_{1/n}`, `c_j = [j/n,(j+1)/n)`, `E ⊂ H` the closed span of `e(L²(c_0))`. The rule `⊗_j e(f_j) ↦ e(Σ_j u^j f_j)`, `0 ≤ j < n`, preserves inner products, because the `u^j f_j` are orthogonal and the kernel is `exp`.
Its range contains every `e(f)`. So it gives a unitary `V_n : E^{⊗n} → H`. Take any Hilbert basis `(ε_a)_{a∈β}` of `E` and `b(w) = V_n(⊗_j ε_{w(j)})`.

1. *Shift.* `R(1/n)V_n(⊗e(f_j)) = e(Σ_j u^{j+1}f_j) = e(Σ_j u^j f_{j-1})`, indices mod `n`, because `u^n = 1`. Hence `R(1/n)b(w) = b(i ↦ w(i-1))`. This is the sign of `IsBinShift`, also at the seam.
2. *Refinement.* Let `v = u_{1/2n}` and `E'` the closed span of `e(L²[0,1/2n))`. Let `D : E → E' ⊗ E'`, `e(f) ↦ e(f|[0,1/2n)) ⊗ e(v*(f|[1/2n,1/n)))`, a unitary. On exponential vectors `V_n(⊗x_j) = V_{2n}(⊗_j Dx_j)`, the factors of `Dx_j` at the places `2j` and `2j+1`, because `v² = u`. So
   `⟨b_{k+1}(w'), b_k(w)⟩ = ∏_j ⟨ε'_{w'(2j)} ⊗ ε'_{w'(2j+1)}, Dε_{w(j)}⟩`. This is `inner_pairOp` with a pair matrix that does not depend on the parent, and its columns are orthonormal because `D` is an isometry.
3. *Support.* Let `a ∈ A(cellArc n r j)` and let `i` be a bin off the run. The matrix units `m_{xy}` of the letter of bin `i` lie in `A(c_i) = 𝓑(P_{c_i})` and commute with `a`. If `w(i) ≠ w'(i)`, then `⟨b w, a b w'⟩ = ⟨m_{w(i)w(i)} b w, a b w'⟩ = ⟨b w, a m_{w(i)w(i)} b w'⟩ = 0`.
   If `w(i) = w'(i)`, the matrix units change both letters to any common letter without changing the value. The bins off the run are finitely many, so this is `IsBinSupportedOn`. If `I` is compactly inside `J`, then for large `k` a cell arc contains `I` and is compactly inside `J`, and `A(I) ⊆ A(cellArc)`.

### 2.6 Numerical check [num]

Fock space over `ℂ⁴` up to degree 7, refinement from 2 to 4 cells, letters in a rotated mode basis without symmetry. Largest errors: kernel `exp⟨f,g⟩` below `1e-16`; `R(1/2)b₀(w) = b₀(w(·-1))` and `R(1/4)b₁(w) = b₁(w(·-1))` exact, and the opposite sign fails;
product formula for the pair matrix exact on 11880 entries; orthonormal columns `2e-16`; formula (1) `2e-12` (`9e-9` at degree 5, so this is the truncation); a one-cell operator is supported on its cell, `3e-17`. The script runs in one second.

## 3. The Lean plan

### 3.1 The model of `Γ`

**Recommendation: an abstract predicate.** `IsExponential (e : K → H)` says `⟪e f, e g⟫ = exp ⟪f, g⟫` and dense span. All of §2 uses only this. Every operator comes from `exists_linearIsometry_of_inner_eq` (ForMathlib/InnerProductFamily), and every identity is checked on exponential vectors.
Sub-Fock spaces are closed spans inside `H`, so no functor `Γ` is needed. One existence proof is hidden behind it.

| Model for the existence | Verdict |
|---|---|
| closed span of `(f^{⊗n}/√n!)_n` in the `ℓ²` sum of the `HilbertTensorPow K n` | **take this**: `inner_ptmul` and the exponential series, about 80 lines [guess] |
| reproducing kernel space of `exp⟨f,g⟩` (`RKHS.OfKernel`, Mathlib) | needs positive semidefiniteness of `exp⟨f,g⟩`. Mathlib v4.36 has no Schur product theorem for `PosSemidef` that I could find |
| symmetric powers | Mathlib has the algebra only (`LinearAlgebra/TensorPower/Symmetric`), no inner product and no Fock space |
| `L²` of finite configurations | the exponential law is easy, but the measure space is new work |

The local algebra is the bicommutant of the operators (1), not of Weyl operators. This avoids analytic vectors and irreducibility of the Weyl relations.

### 3.2 Modules of the first milestone

Names are proposals. Statements: `FreeFieldNet.lean`. Lines and risk are [guess], measured against `IndicatorCylinderNet` (417 lines), `HilbertTensorPow` (526) and `PlaneWaveTower` (661).

| # | Module | Typed output in the scratch file | Lines | Risk |
|---|---|---|---|---|
| 1 | `type-one-factor` | `leftFactor`, `rightFactor`, `centralizer_leftFactor` | 200 | low. `tensor-commutation` or its helpers may contain it |
| 2 | `exponential-space` | `exists_isExponential`, `separableSpace`, `exists_secondQuantisation`, `exists_split`, `expAlgebra`, `commutant_expAlgebra`, `expAlgebra_add` | 450 | medium: closed spans as types in `⊗̂` |
| 3 | `circle-one-particle` | `arcProjection` with its rules, `exists_turnRotation` | 250 | low. `indicatorCLM`, continuity of translations on `Lp` exist |
| 4 | `ultralocal-net` | the net, `IsHaagDual`, `IsStronglyAdditive`, `IsInnerContinuous`, `IsIrreducible`, `IsRotationCovariant`, not commutative | 300 | low. Inner continuity and irreducibility can come from `circle-net-consequences` |
| 5 | `rotation-heat` | `exists_netDynamics`, for every net | 250 | medium: isotypic projections of a circle action |
| 6 | `word-bases-code` | `VacuumWordBases.code` | 60 | none, proved |
| 7 | `ultralocal-code` | `isBinSupportedOn_of_commute`, `eventually_cellArc`, `nonempty_vacuumWordBases` | 450 | medium: `Fin n` against `ZMod n`, grouping `2n` places in pairs |
| | **Milestone** | `exists_circleNet_noncommutative_code` | **≈ 1950** | |

Order: 1, 3, 5, 6 are independent. Then 2, then 4, then 7. The construction can stay private behind one existence theorem, as in `exists_cylinderNet_nonconstant`, so the milestone needs **no database entry**.
Two outputs of 7 are general lemmas that the library lacks: the converse of `IsBinSupportedOn.commute`, and `exists_cellArc_compactlyInside` with a prescribed inner arc. The lifts of the general code probably need the second one as well.

*Proof of `exists_netDynamics`* [paper]. `H` is the Hilbert sum of the eigenspaces `H_m = {ξ : R(x)ξ = e^{2πimx}ξ}`. `Ω ∈ H_0`. Extend `Ω` to an orthonormal basis `ψ_0 = Ω, ψ_1, …` of eigenvectors, countable by separability. `Xψ_n = e^{-n}ψ_n` has all the properties.

With the milestone, `uniformInverse_of_code` (`modules/uniform-inverse/Star.lean`) applies as soon as its own module is verified: a lattice realisation, without any open hypothesis on the net, of a net whose local algebras are non-commutative.

### 3.3 The further fields

| Field | Extra lines [guess] | How |
|---|---|---|
| `rigid` | 250 | §2.4, for every net with one type I factor |
| `tomita` | 0 with `tensor-commutation`, else 80 | |
| weaker `spatial` | 150–200 | §4.2, for type I factors |
| `split` | 250 | three-fold factorisation, two separable spaces of infinite dimension |
| `implementers` | 500 | half-densities on `ℝ/ℤ`; the substitution and the continuity along families are the work |
| failure of the present `spatial` | 100 | §2.3 |

## 4. Where `spatial` is used, and a weaker form

### 4.1 One place

`HasSpatialArcRepresentations` is used in the library only in `CircleNet.IsLocallyNormalFamily.criterion` (`Results/Nets/ReferenceVacuumCopy.lean:96`). `vacuum` and `vacuum_three` pass it on. The accepted proof of `moving-vacuum-data-exists` uses it only through `vacuum_three` (its list of inputs, `lamport.tex:76`).
The draft of `cyclic-vector-code-exists` only hands it to `moving-vacuum-data-exists` (step ⟨1⟩11). The absorbing unitaries come from the split with `b = 1` (R5), and may not be switched back to `spatial`.

`criterion` applies the hypothesis to `π_{I.compl}`, where `π` is a locally normal family on **all** proper arcs. So this suffices:

    def CircleNet.HasSpatialArcFamilies (A : CircleNet H) : Prop :=
      ∀ π : ProperArc → (H →L[ℂ] H) → (H →L[ℂ] H), A.IsLocallyNormalFamily univ π →
        ∀ I : ProperArc, ∃ V ∈ unitary (H →L[ℂ] H), ∀ a ∈ A.algebras I, π I a = V * a * star V

[lean]: the present hypothesis implies it. `criterion` holds with it. The whole verified file compiles with it, all three outputs included, with one changed line in one proof.

### 4.2 The ultralocal net satisfies it [paper]

Let `π` be a locally normal family on all proper arcs and `I` an arc. Choose an arc `J` compactly inside `I.compl` such that `I ∪ J` lies in a proper arc `L`. By compatibility `π_I(A(I))` and `π_J(A(J))` are images under `π_L`, so they commute.
`π_J(A(J))` is a normal unital image of an infinite type I factor, so it contains isometries `t_1, t_2, …` with `Σ t_i t_i* = 1`. A normal unital representation of `B(H_I)` is a multiple of the identity representation of `B(H_I)`. Its multiplicity space carries the `t_i`, so the multiplicity is countably infinite. The same holds for `a ↦ a` on `A(I)`. So the two are unitarily equivalent. ∎

**Answer to the question of the brief.** For a net where only the present `spatial` fails, the planned construction does not apply as it is stated. Its proof goes through with the weaker form: checked in Lean for the verified module, by reading the two Lamport proofs for the rest.

### 4.3 It follows from the other fields [paper, one literature input]

**Claim** (`hasSpatialArcFamilies_of_split`). Let `H` be separable and `A` Haag dual, strongly additive and spatially split. Then `A` has spatial arc families.

*Proof.* `A` is irreducible (`circle-net-consequences`). The split gives `H ≅ H ⊗ H`, so `dim H` is 1 or infinite. The case 1 is trivial.

1. *`A(I)` is a factor.* An element of the centre commutes with `A(I)` and with `A(I)' = A(I.compl)`. Cut an arc at the end points of `I` that it contains: by strong additivity its algebra is generated by algebras of arcs inside `I` or inside `I.compl`. So the element commutes with all local algebras and is a scalar.
2. *Each `A(J)` contains isometries `t_1, t_2, …` with `Σ t_i t_i* = 1`.* Take `M₂` compactly inside `J` and the split unitary `W` for the arcs `J.compl` and `M₂`. `W*(1 ⊗ B(H))W` commutes with `W*(a ⊗ 1)W = a` for `a ∈ A(J.compl)`, so by Haag duality it lies in `A(J)`.
3. With `I, J, L` as in 4.2, `π_L(t_i) ∈ π_I(A(I))'` and `t_i ∈ A(I)'`. So the commutants of `π_I(A(I))` and of `A(I)` are properly infinite. `π_I` is faithful, because `A(I)` is a factor.
4. An isomorphism of von Neumann algebras on separable spaces with properly infinite commutants is implemented by a unitary [lit: Blackadar, *Operator Algebras*, III.2.2.8 and III.2.2.9, pp. 267–268, with III.1.3.7, p. 244; `refs/blackadar/Cycr.pdf`]. The corollary is stated for the algebras; its proof is for the given isomorphism, as a representation. ∎

*A shorter proof without the literature input* (orchestrator, [paper], unreviewed). It uses only the split, Haag duality and separability. Let `dim H = ∞`; the case `dim H = 1` is trivial, and `H ≅ H ⊗ H` leaves no other.

1. Choose an arc `L` with `I` compactly inside `L`, and an arc `J` compactly inside `L.compl` such that `L ∪ J` lies in a proper arc `M`.
   Let `W` be the split unitary for `I` and `L.compl`, whose closures are disjoint, and `N = W*(B(H) ⊗ 1)W`. With `b = 1`: `A(I) ⊆ N`. With `a = 1`: `N` commutes with `A(L.compl)`, so `N ⊆ A(L.compl)' = A(L)`.
2. `T ↦ π_L(W*(T ⊗ 1)W)` is a normal unital representation of `B(H)` on `H`. By the argument of §2.4, step 2, and a maximal orthogonal family, it is a multiple of the identity representation. The multiplicity is at most countable.
3. The multiplicity is infinite. As in step 2 of the first proof, `A(J)` contains isometries `t_1, t_2` with `t_1*t_2 = 0`. Their images under `π_M` are isometries with orthogonal ranges, so `π_M(t_1)` is not unitary. They commute with `π_M(A(L)) = π_L(A(L))`, because `A(J)` commutes with `A(L)`. The commutant of a multiple of finite multiplicity is a matrix algebra and contains no isometry that is not unitary.
4. `T ↦ W*(T ⊗ 1)W` has countably infinite multiplicity too. So there is a unitary `V` with `π_L(x) = VxV*` for all `x ∈ N`, in particular for `x ∈ A(I)`, where `π_L = π_I`. ∎

This needs one lemma on normal representations of `B(H)`, which `rigid` in §2.4 needs as well, and no factor theory, polar decomposition or Cantor–Bernstein. [guess] 250–350 lines.

Consequence: "interval algebras of type III" can go from the hypotheses of the star. In Lean step 4 of the first proof needs that normal representations of a factor are not disjoint, partial isometries by polar decomposition, and a Cantor–Bernstein argument: 600–1000 lines [guess].
Until then the field in the weaker form is a consequence of the others on paper, like `tomita` a hypothesis that restricts no net.

## 5. What would be learned

### 5.1 What the net tests that `PlaneWaveTower` does not

| | `PlaneWaveTower` | ultralocal net |
|---|---|---|
| space, alphabet | `ℂ²`, two letters | infinite-dimensional, infinite alphabet that depends on the stage |
| local algebras | scalars | non-commutative factors |
| Haag dual, irreducible | no | yes |
| lifts | scalars | every local operator, with bin supports used |
| pair isometry | sparse, finite sums | general, infinite sums |
| code | proper subspace | all of the stage space |
| gates, depth, width | none | none |
| finite spin tower and spectral cutoff | explicit | through `finite-spin-tower-exists` |

### 5.2 Weaknesses of the star

| Weakness | Removed by the ultralocal net | By a chiral free field |
|---|---|---|
| the final theorem is only known for the trivial net | yes | yes |
| all fields together have only the trivial example | yes, **with the weaker `spatial`** | yes |
| Haag duality and bin supports untested on non-commutative algebras | yes | yes |
| code with gates | no | yes |
| type III, cyclic separating vacuum | no | yes |
| non-trivial sectors, `ρ` and `η` not the identity | no | lattice and even fermion nets, not a holomorphic net |
| positive energy, heat tied to the rotations, chiral theorem | no | yes |

The ultralocal net also shows two limits of the statement of the star. First, the heat may be non-local: `X = Γ(e^{-h})` with `h = |m|+1` moves operators out of every arc at once, and the star realises it. The star makes no claim about locality of the time evolution, and this example shows that it cannot be read into it.
Second, `NetDynamics` alone excludes no rotation covariant net on a separable space (§3.2). "Trace-class heat" restricts the net only where `X` is the rotation heat (chiral) or implements the time evolution (full). The text of the final theorem should say so.

### 5.3 Independence of the hypotheses

"Fails alone" means: all other fields of `IsRationalVacuumNet` hold.

| Field | Example | Status |
|---|---|---|
| present `spatial` | ultralocal net: fails alone | [paper] |
| weaker `spatial` | none: it follows from `haag`, `additive`, `split`, `dynamics` | [paper], §4.3 |
| `haag` | `A(I) = ℂ` on an infinite-dimensional separable space: fails alone | [paper] |
| `additive` | even part of the ultralocal net on the even Fock space, `A(I)` = operators of `B(H_I)` that commute with the parity. `haag`, `split`, `rotation`, `dynamics`, `implementers`, `tomita`, weaker `spatial` hold. For `I∖{p} = I₁ ∪ I₂` the parity of `I₁` commutes with `A(I₁)` and `A(I₂)`, but not with `A(I)` | [paper]. `rigid` holds too (argument of the reviewer, C4, not read by anybody else), so `additive` fails alone |
| `split` | constant diagonal net on `ℂ²`: fails alone in the star without `spatial`. The net is reducible; for irreducible nets this is open | reviewer, C3: `haag`, `additive`, `rotation`, `implementers`, `rigid` in Lean (scratch), `dynamics` [paper] |
| `rigid` | `U(1)`-current net, §6.2: fails alone if its other fields hold | [lit] and [paper] |
| `dynamics` | none on a separable space with `rotation`; on a non-separable one it fails alone, so its content for `(A, R)` is that `H` is separable | [paper], reviewer C5 |
| `tomita` | none, a general theorem | |
| `implementers` | open | |

Not a field and not implied: a cyclic separating vacuum.

## 6. Candidate 2: a true chiral free field

### 6.1 Which fields hold

In every conformal net with positive energy and cyclic vacuum: `rotation`, `haag`, inner continuity (additivity), factors of type III₁, hence both forms of `spatial` [lit: Guido–Longo, Prop. 1.1 and 1.2, pp. 5–6]. The split follows from trace-class rotation heat [lit: D'Antoni–Longo–Rădulescu, arXiv:math/9810003, Thm 3.2, p. 11].

| Net | `additive` | `rigid` |
|---|---|---|
| `U(1)`-current | holds [lit: Buchholz–Schulz-Mirbach, DESY 90-040, p. 20 (scan): duality on the line for the current, with an argument; Carpi, arXiv:math/0306425, p. 25] | **fails**, §6.2 |
| even part of one real chiral fermion | holds [lit: Böckenhauer, hep-th/9407079, Lemma 4.1, p. 18, duality on the punctured circle; a weak limit argument] | holds if the net is `Vir_{1/2}` (§6b of the audit named below), which is completely rational [lit: Kawahigashi–Longo, arXiv:math/0407263, p. 4, and math/0201015, Cor. 3.4, p. 15] |
| lattice net | holds, completely rational [lit: Bischoff, arXiv:1108.4889, Prop. 3.10, p. 13, citing Dong–Xu] | holds, by the KLM truths of the database |
| holomorphic net (E8) | holds [lit: Kawahigashi–Longo, math/0407263, Def. 2.6, p. 8, and p. 9] | holds with `ρ = id`: no non-trivial representation [lit: Longo–Xu, arXiv:math/0309366, Cor. 7.3, p. 31] |

The equivalence of duality on the line with strong additivity is KLM, arXiv:math/9903104v2, p. 8, for conformal nets. The fermion net itself is excluded by `CircleNet.locality`.

`audits/2026-12-22-hypotheses-on-a-known-net.md` (not reviewed) goes through all fields for the Virasoro nets with `c < 1` and finds none that fails. It has sources for `implementers` (Toledano-Laredo, Thm 6.1.1), which I did not read, and it treats `Vir_{1/2}` as the even fermion net.
On paper that net is the strong example of the star. The ultralocal net is the one that Lean can reach.

### 6.2 `rigid` fails for the `U(1)`-current net [paper, with literature input]

The irreducible sectors are a family `α_q`, `q ∈ ℝ`, of index 1 [lit: Longo–Xu, §7.3.1, p. 32]. Let `π` be the direct integral of `α_q`, `q ∈ [0,1]`, all localised in the same arc. It is locally normal and satisfies the criterion. A subrepresentation `ρ` is a direct integral over a set `E` of positive measure. An isometry `R ∈ (id, ρη)` has components `R_q ∈ (id, α_q η)`, non-zero for `q` in a set of positive measure.
So `η` contains `α_{-q}` for uncountably many `q`. These are irreducible and inequivalent, so their ranges are orthogonal, and `H` is not separable. Contradiction. The measurable choice of the implementers of `α_q` is not written out. §15 of the audit has a second, longer argument that does not use the classification of the sectors. Both agree.

### 6.3 What Lean would need [all guess]

| Field | Tools | Lines |
|---|---|---|
| net, locality, rotations | Weyl operators on exponential vectors (`U(1)`), or the self-dual CAR algebra (fermion) | 1000 |
| `dynamics` with the rotation heat | second quantised trace, Euler product | 300 |
| `haag` | one-particle duality of real subspaces, then `real-commutant-criterion`. For Bose fields the step is `R(H') = R(H)'` [lit: Bischoff, Prop. 3.4(3), p. 9] | 1500–2500 |
| `additive` | real one-particle density at a point; for the even fermion algebra the weak limit argument of Böckenhauer | 500 |
| `implementers` | implementation of Bogoliubov transformations, projective cocycle, continuity | 2000 |
| `split` | nuclearity gives a split inclusion, then standard form | 2500 or more |
| present `spatial` | type III: modular group, Bisognano–Wichmann, ergodicity, comparison of projections | 2500 or more |
| weaker `spatial` | §4.3, once `split`, `haag`, `additive` are there | 600–1000 |
| `rigid` | KLM: index of two-interval inclusions, conjugates, disintegration | not realistic |

**Too far away:** Mathlib has no modular theory, no Bisognano–Wichmann, no nuclearity, no index theory and no implementation theorem for Bogoliubov transformations. No net of this kind reaches the star without all fields, because it has no code without gates that I know of.

**Can `spatial` alone be reached?** The present form is type III of every arc algebra (the notes of `circle-net-spatial-arc-representations` say equivalent, for a cyclic vacuum). There is no way around a proof of type III, so not at a reasonable cost. With the weaker form the question disappears.

There is also no ultralocal way out: if `A(I) ∨ A(I.compl)` is a tensor product and `A` is irreducible and Haag dual, then `A(I) ⊗ A(I)' ≅ B(H)` and `A(I)` is of type I. A net with `split` and type III must have correlations across the end points of its arcs.

If a chiral example is wanted for its own sake, take the even fermion net as a `LocalMobiusNet` with Haag duality, about 4000–5000 lines [guess]. Its one-particle space and its projections `P_I` are those of the ultralocal net. It would be the first non-trivial `LocalMobiusNet`, but it does not reach the star.

## 7. Recommendation

| Step | Content | Lines [guess] | Gain |
|---|---|---|---|
| 0 | Ruling on `spatial`: replace the present form by `HasSpatialArcFamilies` | 30 changed, three interfaces and the star | the star has a non-trivial example with all fields |
| 1 | first milestone, §3.2 | 1950 | a lattice realisation of a net with non-commutative algebras, no open hypothesis |
| 2 | `rigid`, weaker `spatial`, `split`, `implementers`, §3.3 | 1200 | all fields of the star hold together for a non-trivial net |
| 3 | `hasSpatialArcFamilies_of_split`, §4.3 | 600–1000 | one hypothesis fewer |
| – | candidate 2 | > 15000 | not now |

Step 0 changes a verified interface (`reference-vacuum-copy`), an accepted one (`moving-vacuum-data-exists`) and a draft (`cyclic-vector-code-exists`). It is cheapest before the last two go to Lean. Steps 1 and 2 are useful without step 0, but then the present `spatial` fails for the example, and the star still has only the trivial net.

## 8. Proposed database entries

1. `circle-net-spatial-arc-families`, *spatial arc families*: for every locally normal family `π` of `A` on all proper arcs on the space `H` itself \dref{locally-normal-family} and every proper arc `I` there is a unitary `V` on `H` with `π_I(a) = VaV*` for all `a ∈ A(I)`.
   Lean form as in §4.1. It replaces `circle-net-spatial-arc-representations` in the interfaces of §4.1. Example: the trivial net. Non-example: the constant diagonal net on `ℂ²`. Advisor's decision, because it changes a verified interface.
2. If §4.3 is taken up before its input is proved in Lean: a truth for Blackadar III.2.2.9, p. 268.
3. Nothing for the milestone if the construction stays private.

## 9. Open points and defects found

- §2 to §5.3 were read by an independent reviewer. §6 was read only in the argument of §6.2, the estimates not at all.
- Not decided: independence of `implementers`; independence of `split` among irreducible nets.
