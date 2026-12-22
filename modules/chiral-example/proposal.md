# A non-trivial chiral conformal net in Lean: design note

> Written before ruling 1 of `briefs/chiral-example.md`. "Ising net" here means the even part of the real free fermion. No identification with the Virasoro net at c = 1/2 is proved
> (audits/2026-12-22-fermion-example.md, finding 4).

Design note, approved by the advisor on 2026-12-22 (`briefs/chiral-example.md`). It was written before any module was opened.
**Independent review:** `review-1.md`, no blocker, every point complete after the repairs that it writes out. §§3.2 and 3.3 are corrected after it; where the review says more, the review counts.
Author: Claude Opus 5.6 (design worker), 2026-12-22.

Marks: **[paper]** proved in this note, read by the reviewer. **[lean]** proved in Lean in a scratch file, without `sorry`. **[num]** computed in a finite model. **[lit]** read at the source, with the
locator of §7. **[ref]** cited in a source that was read, not opened itself. **[guess]** an estimate.

Drafts, in `scratch/chiral-example/` (ignored by git):
- `KeyLemma.lean`, 200 lines, no `sorry`: the core of Haag duality without modular theory (§3.2) [lean].
- `Statements.lean`: the first definitions, the main statements and the target all elaborate. 8 theorems have `sorry`. Without `sorry`: `IsFockRep.inner_apply`.
- `check.py`, `check2.py`: finite models, under one second each.

## 1. Recommendation

1. **Build the Ising net as the even part of one real Neveu–Schwarz fermion** (candidate a). Every field of the chiral case then has a proof on paper [paper] with no literature theorem as input.
2. The fermion net itself is not a `LocalMobiusNet`. It fails `locality` and the type of `U` (§3.1). The even part has neither defect.
3. **Haag duality** needs no Tomita theory. It follows from the verified criterion `eq_commutant_iff_forall_inner_eq_zero` and one lemma on alternating projections. That lemma is proved [lean].
4. **Implementers** come from a second quantisation whose Hilbert–Schmidt condition is two integrations by parts in Fourier modes. **Yes, this is elementary.**
5. **Split** can be proved directly. No trace class argument and no literature truth is needed: one explicit real rotation is implemented by the same theorem as the diffeomorphisms.
6. **Finite two-interval index** has a short explicit proof: the average over two order-two automorphisms, with constant 1/4.
7. **Energy and trace** are a product formula, `∏ (1 + e^{-t(n+1/2)}) < ∞`.
8. Holomorphic candidates (b) have index one, which saves the smallest module and costs Weyl operators, charged sectors and a cocycle, or a Ramond sector. Not recommended.
9. Size: 18 modules, about 6600 lines [guess]. The old guess "more than 15000 lines" in `modules/free-field-net/proposal.md` §1.6 assumed modular theory and nuclearity.
10. Start with four independent modules: M1 `alternating-standard-subspace`, M2 `fock-representation`, M5 `arc-uniqueness`, M6 `oscillatory-fourier`. Stop after M4 `even-duality` for a decision.

## 2. Candidates

One column for each candidate. "same" means as in column (a).

| Field | (a) even part of one real fermion | (c) even part, or fixed points, of `n` fermions | (b1) even unimodular lattice net (E₈) | (b2) E₈ from 16 fermions |
|---|---|---|---|---|
| `LocalMobiusNet` | CAR on `ℓ²(Finset ℕ)`; restrict to the even part | same, `h ⊗ ℂⁿ` | Weyl operators, all charges, cocycle for locality | even part of 16 fermions plus the Ramond spinor sector |
| `dynamics` | product over modes | same | theta function over eta | same, plus the spinor character |
| `haag` | M1 + Rieffel | even part: same. Fixed points of a group: one more averaging step | Weyl duality, then an extension by charges | extension of the net of (c) |
| `additive` | one weak limit | same | Weyl version, then charges [lit, DX] | from (c) |
| `implementers` | Shale–Stinespring + Fourier | same | Segal–Sugawara or bosonic Shale, zero modes | also needed in the Ramond sector |
| `split` | explicit rotation, or the truth `trace-class-implies-split` | same | bosonic version of the rotation; literature uses trace class [lit, DX] | from (c), one more step |
| `index` | two averages, constant 1/4 | same for the even part; at most `4·` order² [guess] | one: two-interval duality with charge transporters [lit, KL2] | same difficulty as (b1) |
| New analysis beyond (a) | none | none | exponentials of unbounded fields, or a Weyl algebra with multiplier | twisted sector, spin field |
| Size [guess] | 6600 lines | +200 (even part), +800 (fixed points) | 12000 | 12000 |

Columns (b1) and (b2) are outlines, not proofs. The entries of (b2) are from general knowledge, except the E₈ example of KL2 p. 9, which uses Ising nets and a code.

Others:
- **U(1)-current net.** Simplest Bose net, but the `index` field is false: truth `abelian-current-net-sectors`. I expect the other fields to hold [guess].
- **Virasoro nets with `c > 1`.** `additive` is false: truth `virasoro-duality-failure-above-one`.
- **Virasoro net with `c = 1/2` defined by its stress tensor.** The truth `virasoro-net-completely-rational` covers it. That it is the net (a) is standard, but I did not look up a proof. Every field is harder from this
  side. In Lean we should say "even part of the real fermion" and not "Virasoro net". The identification is not needed and not claimed.
- **Loop groups at higher level.** They contain the fermion analysis of (a) and need much more.

**Two fermions?** With `n = 2` one symmetry, `θ = e^{iπ·charge}`, makes the index step a little shorter. It does not help the split, and it doubles nothing else. All modules below are written for a
complex Hilbert space `h` with real subspaces `V_I`. So `n` fermions come at the price of one tensor factor in M7. I recommend `n = 1` first.

## 3. The construction

### 3.1 What "graded local, not local" means here

The fermion net is `F(I) = {c(f) : f ∈ V_I}''` on the Fock space `𝓕`, with `Γ` the parity.
- `LocalMobiusNet.locality` asks `Commute a b` for all `a ∈ A(I)`, `b ∈ A(J)`, `I ∩ J = ∅`. In `F` two fields anticommute. The definition has no grading, and a twist does not help: the twisted net has the same defect.
- `LocalMobiusNet.U` is a representation of `PSL(2,ℝ)`. In `F` the rotation by one turn is `Γ ≠ 1` (CKL Proposition 8, p. 8 [lit]). So `U` exists only on `SL(2,ℝ)`.
- On the even part `H = {ξ : Γξ = ξ}` with `A(I) = {c(f)c(g) : f, g ∈ V_I}''` restricted to `H`, both are repaired: even words commute, and `Γ = 1` (CKL p. 6 [lit]).
- `CircleNet` and `IsHaagDual` have the same form, so `F` satisfies `haag` only with a twist. No predicate should be changed. The even part satisfies the predicates as they are.

### 3.2 One-particle space and Haag duality

`h = ℓ²(ℕ)` with energies `n + 1/2`. A real fermion is a real antiperiodic function of the turn. In periodic form: `f ∈ TurnL2` with `conj f(t) = e^{2πit} f(t)`, so `f̂(-n-1) = conj f̂(n)`.
`κ(f)_n = √2 conj f̂(n)`, `n ≥ 0`, is a real isometry onto `h`. `V_I = κ{f : f = 0 off I}`. Then `V_I^⊥ = V_{I'}` for the real part of the inner product, for one arc and for two.
The field is a real-linear `c` with `c(f)* = c(f)`, `c(f)² = ‖f‖²`, and `c(f)Ω + i c(if)Ω = 0`.

**Even duality** [paper]. Let `V` be a standard real subspace of `h` and `𝓔(V)` its even algebra on `H`. Then `𝓔(V)' = 𝓔(V^⊥)`.
1. By Rieffel's criterion it is enough: if `ζ ∈ H` is real orthogonal to `aΩ` and to `ibΩ` for all self-adjoint `a ∈ 𝓔(V)`, `b ∈ 𝓔(V^⊥)`, then `ζ = 0`.
2. For real orthogonal `v₁, …, v_{2n} ∈ V` the operator `iⁿ c(v₁)⋯c(v_{2n})` is self-adjoint. On `Ω` it gives `iⁿ v₁∧…∧v_{2n}` plus terms of lower degree. All `⟨v_j,v_k⟩` are imaginary, so these are real
   multiples of the same vectors in degree `2n-2`. By induction all `iⁿ v₁∧…∧v_{2n}` lie in the real span of the `aΩ`. The same for `V^⊥ = -iK'`, where `K = V` and `K'` is the symplectic complement.
3. So it is enough that `K^{∧m} + iK'^{∧m}` is dense in `Λ^m h`. Let `ζ ∈ Λ^m h` be orthogonal to it, and let `⟨T u, x⟩ = ⟨ζ, x ∧ u⟩`. Then `T : Λ^{m-1}h → h` is antilinear. With `K₁` the closed real span of
   the wedges of `m-1` vectors of `K`, the orthogonality says `T K₁ ⊥ K`. By induction `K₁'` is the closed real span of the wedges of `m-1` vectors of `K'`, so `T K₁' ⊂ K'' = K`. `K₁` is standard: the complex spans of both families are
   dense, and `K₁ ∩ iK₁` is complex orthogonal to the second one.
4. **Key lemma [lean]** (`antilinear_eq_zero`): if `K₁` is a standard subspace, `K₂` a closed real subspace, `T` bounded and antilinear, `T K₁ ⊥ K₂` and `T K₁' ⊂ K₂`, then `T = 0`.
   Proof: let `p, q` be the real projections onto `K₁, iK₁`. The hypotheses give `‖Tx‖ ≤ ‖Tqx‖` on `K₁` and `‖Tx‖ ≤ ‖Tpx‖` on `iK₁`. So `‖Tpx‖ ≤ ‖Tp(pqp)ⁿx‖ → 0`, since `K₁ ∩ iK₁ = 0`.

[num] In four modes with random subspaces: `dim 𝓔(V)' = dim 𝓔(V^⊥) = 8`, and the two algebras agree.

**Standardness** of `V_I`, for one or two arcs: a square integrable function whose Fourier coefficients vanish for `n < 0` and that vanishes on an arc is zero. Mollify; the extension to the disc is continuous up to the
circle and vanishes on an arc; the product of finitely many rotated copies vanishes on the whole circle (Wassermann §14, first proof of (a), p. 20, uses reflection [lit]). The vacuum is cyclic for the same reason.

### 3.3 The remaining fields

**`additive`** [paper], after Böckenhauer Lemma 4.1, pp. 18–20 [lit]. Let `p` split `I` into `I₁, I₂`, and `f_i ∈ V_{I_i}`. Choose `h_i ∈ V_{I_i}` with `λ = ⟨h₁,h₂⟩ ≠ 0`; this exists, for otherwise `V_{I₂} ⊂ V_{I₁'} ∩ iV_{I₁'} = 0`.
Move them by Möbius dilations that shrink to `p`. Then `c(h₁)c(h₂) → λ` weakly, so `c(f₁)c(h₁)·c(h₂)c(f₂) ∈ A(I₁) ∨ A(I₂)` tends to `λ c(f₁)c(f₂)`. The point `p = ∞` is not special.

**`implementers`** [paper]. *Shale–Stinespring*: a real isometry `R` of `h` onto `h₂` with `Σ_n ‖R₋e_n‖² < ∞`, `R₋f = (Rf + iR(if))/2`, is implemented by a unitary. Proof without the spectral theorem: let `n_i` be the commuting number
operators of the new basis. Then `‖(1 - ∏_{k<i≤m}(1-n_i))Ω‖² ≤ Σ_{i>k}‖R₋e_i‖²`. So for large `k` a non-zero vector is killed by all new `a_i`, `i > k`. The other `k` operators `a_i` are applied one after the other where they do not
vanish. This gives the new vacuum. The same estimate gives the overlap bound `1 - |⟨Ω,UΩ⟩|² ≤ Σ‖R₋e_n‖²` ([num]: ratio at most 0.50 in 200 cases; the review shows that the constant 1 is
best in general and 1/2 for an even implementer). Applied to the relative maps `R_{s₀}⁻¹R_s` it implies projective continuity. Every implementer is even or odd, and near the identity it is even. A path to the identity then shows that every
diffeomorphism implementer is even. Wassermann §3, pp. 9–11 [lit], uses the spectral theorem.
*Hilbert–Schmidt bound*: the antilinear part has the entries `∫ a(t) e^{2πi(sφ(t) - rt)} dt` with half-integers `r > 0 > s`, `a` smooth, `φ' > 0`. The phase has derivative at most `-c(r+|s|)`. **Two** integrations by parts
give `C/(r+|s|)²`, which is square summable; one is not enough. `C` is locally uniform in smooth families. The same lemma with `φ = id` covers multiplication by smooth functions; for those Wassermann p. 11 has `‖[P,m(f)]‖₂ ≤ ‖f'‖₂` [lit].
*Locality*: a diffeomorphism localised in `I` acts on `V_{I'}` as `±1`. So `U_g` commutes with `A(I')`, and Haag duality puts it into `A(I)`. *Multiplicativity*: `c` is irreducible.

**`split`** [paper]. For `J ⋐ I` find a real orthogonal `R : h → h ⊕ h`, onto, with Hilbert–Schmidt `R₋`, which maps `f ∈ V_{I'}` to `(f,0)` and `f ∈ V_J` to `(0,f)`.
- *Absorption* `T`: in the gap `I ∖ J` take wave packets `g_n = φ_n cos(2πN_n t)`, `g'_n = φ_n sin(2πN_n t)` with disjoint supports and `Σ‖ig_n - g'_n‖² < ∞` ([num]: 1.5e-2, 1.5e-4, 2.9e-8 at `N = 50, 200, 800`). A Hilbert hotel on their
  span `W` gives `W ≅ W ⊕ h`. `T` is `x ↦ (x,0)` on `W^⊥`. Its antilinear part is Hilbert–Schmidt because `W` is complex up to a Hilbert–Schmidt error.
- *Rotation*: `(a,b) ↦ (cos α·a - sin α·b, sin α·a + cos α·b)` with a smooth `α(t)`, `π/2` on `J` and `0` on `I'`.
The implementer `U_R : 𝓕 → 𝓕 ⊗ 𝓕` takes `𝓔(V_{I'})` to the first factor and `𝓔(V_J)` to the second. `U_R H` is the even or the odd part of the
product, for `U_R` may be odd. In both cases it is `𝓕 ⊗ H`, for instance `(ev⊗ev) ⊕ (odd⊗odd) ≅ 𝓕 ⊗ H` by `1 ⊕ (1⊗c(g))` with a unit `g ∈ V_{J'}`. The operators `1 ⊗ T` there form a type I factor in the
spatial form of `IsTypeIFactor`. It contains `A(J)` and commutes with `A(I')`, so it lies in `A(I)`. The idea of a local flip is that of D'Antoni and Longo (1983) [ref].

**`index`** [paper]. Let `I₁, I₂` be the arcs and `I₃, I₄` the gaps. `M = twoArcDual = (𝓔(V₃) ∨ 𝓔(V₄))'`, `N = twoArcAlgebra = 𝓔(V₁) ∨ 𝓔(V₂)`.
- `E₁(x) = (x + wxw*)/2`, `w = c(f₃)c(f₄)` with unit `f_j ∈ V_j`. Its values on `M` commute with `𝓔(V₃)`, `𝓔(V₄)` and `w`, which generate `𝓔(V₃⊕V₄)`. By even duality the image is `𝓔(V₁⊕V₂)`.
- `E₂(x) = (x + vxv*)/2`, `v` an even unitary with `v c(f) v* = ∓c(f)` on `V₁`, `V₂`. It implements `R⁻¹(1 ⊕ -1)R` with the `R` above; if it is odd, multiply by `c(g)`, `g` in a gap. `𝓔(V₁⊕V₂) = N + N c(f₁)c(f₂)`, and `E₂` keeps `N`.
- `E₂E₁(x) ≥ x/4` for `x ≥ 0`. So `HasFiniteIndex` holds with `c = 1/4`.
This is a direct argument, not an orbifold theorem. It agrees with `μ = [F:A]²·1 = 4` from Longo, Lemma 22, pp. 19–20 [lit], and Longo–Xu p. 9, `μ_F = 1` [lit]. [num]: in four modes the dimensions are 16, 8, 4, and `E₂E₁` maps onto `N`.

**`dynamics`, `rotation`** [paper]. `X = diag exp(-Σ_{n∈S}(n+1/2))` on the even finite sets `S`. `Tr X^t ≤ ∏(1+e^{-t(n+1/2)}) < ∞`; the value 1 is taken only at `S = ∅`.

## 4. Check against the Lean definitions

Read in `lean/CftAnyons/Defs/`, not in the docstrings.

| Definition | What it asks | Holds because |
|---|---|---|
| `ProperArc`, isotony | open connected sets whose complement has interior; `∞` allowed | `V_I` is defined by the turn, `∞` is the turn 1/2 |
| `locality` | disjoint arcs, also with common end points | `V_I ⊥ V_J`, fields anticommute, even words commute |
| `U : PSL →* unitary`, `stronglyContinuous` | an honest representation of `PSL` | `Γ(u_g)` on `SL`, `u_{-1} = -1`, `Γ(-1) = 1` on `H`; descend to the quotient |
| `positiveEnergy` | `U(rot θ)ξ = e^{inθ}ξ`, `n < 0` only for `ξ = 0` | with the conjugate in `κ` the rotation acts as `e^{+iθ(n+1/2)}`; on `H` the energies are integers `≥ 0` |
| `vacuum_cyclic` | dense orbit of the global bicommutant | already for one arc, §3.2 |
| `IsRotationCovariant` | period one turn, `Rot x = U(mobiusRot(2πx))` | `LocalMobiusNet.toCircleNet_isRotationCovariant`; on `F` it would fail |
| `U(rot t) = stripUnitary X t` | `stripUnitary X t · X = X e^{-it log X}` | `log X = -E`, so it is `e^{+itE}`: **the sign agrees**. Unique, since `X` has dense range |
| `NetDynamics` | `0 ≤ X ≤ 1`, injective, fixed line `ℂΩ`, `X^t` trace class for all `t > 0`, commutes with `Rot` | §3.3 |
| `IsHaagDual`, `IsStronglyAdditive` | complement in the circle; the cut point may be `∞` | end points are null sets; covariance |
| `LocalImplementers` | (D2) closure of the moved points in `I` implies `U_g ∈ A(I)`; (D3) up to a phase | `g` is the identity on `I'`; the sign of the half-density is constant there |
| `IsProjectivelyContinuous` | any `S ⊂ ℝⁿ`, lifts smooth at `S × ℝ`; only `‖⟨η,Uξ⟩‖` | local bounds near `s₀`; phases drop out |
| `HasSplitProperty` | all `J ⋐ I`, factor in the spatial form of `IsTypeIFactor` | the gap has two components, one is enough |
| `twoArcDual` | commutes with `A(J)` for **bounded** `J` disjoint from both arcs | the outer gap contains `∞`. The bounded arcs in its two halves generate its algebra by inner continuity of `V_I` and strong additivity at `∞` |
| `HasFiniteTwoIntervalIndex` | bounded arcs with **disjoint closures** | then both gaps are arcs, and `R` exists |

No field fails, and no definition has to be changed. The theorem `exists_chiral_example` in `Statements.lean` adds that the arc algebras do not commute, so that the trivial net is excluded.

## 5. Fields, sources, what we have, what is missing

| Field | Known proof [lit] | Have | Missing | Lines [guess] | Shorter proof for this net |
|---|---|---|---|---|---|
| net, covariance | CKL §2.1, p. 6 | `IsExponential` as a model, `arcProjection`, PSL action | Fock space, `SL` on spinors | 2000 | CAR on `ℓ²(Finset ℕ)`, no quotient |
| `haag` | Wassermann §13–15, pp. 19–21; BJL Theorem 7.1, p. 27; CKL Theorem 5, p. 7, all by modular theory | Rieffel criterion, Mathlib `StandardSubspace` | degree induction, uniqueness on an arc | 900 | §3.2, no modular theory |
| `additive` | Böckenhauer Lemma 4.1, pp. 18–20 | `ArcProjectionRules` | one weak limit | 150 | yes, §3.3 |
| `implementers` | Wassermann §3, pp. 9–11; Tener Theorem 2.10 to Corollary 2.17, pp. 9–10; Araki [ref] | `diffeo-unitaries` (`exists_unitary_circleDiffeo`) | Shale–Stinespring, Fourier bound | 1600 | elementary, §3.3 |
| `split` | BDL Corollary 6.4, p. 20 (truth); MTW Theorem 5.4, p. 21 (truth) | `HilbertTensor`, `IsTypeIFactor` | the rotation `R` | 900 | yes, §3.3 |
| `index` | Longo Lemma 22, pp. 19–20, with Longo–Xu p. 9 | `IsNormalExpectation` | the two averages | 350 | yes, §3.3 |
| `dynamics` | product formula | `StripUnitary`, `extendedTraceNorm` | diagonal trace | 350 | yes |

Mathlib v4.36.0 has the Clifford algebra (algebraic), standard subspaces and the mean ergodic theorem. A search for `HilbertSchmidt` and `Hardy` found nothing usable, and it has no Fock space.

## 6. Plan

Lines are guesses. "Lib" are modules of the library that are verified.

| | Module | Content | Needs | Lines |
|---|---|---|---|---|
| M1 | `alternating-standard-subspace` | `(pqp)ⁿ → 0`; key lemma. Proof exists in scratch | – | 200 |
| M2a | `fock-representation-exists` | `IsFockRep` on `ℓ²(Finset ℕ)`, signs | – | 300 |
| M2b | `fock-representation-rules` | CAR, wedge vectors and their inner products, degree, parity, irreducibility | – | 400 |
| M3 | `shale-stinespring` | implementer, uniqueness up to phase, overlap bound, parity, strong limits | M2b | 500 |
| M4 | `even-duality` | §3.2, steps 1 to 3 | M1, M2b, Lib `real-commutant-criterion` | 500 |
| M5 | `arc-uniqueness` | one-sided Fourier series that vanish on an arc | – | 200 |
| M6 | `oscillatory-fourier` | the bound `C/(r+\|s\|)²`, uniform in families | – | 450 |
| M7 | `majorana-one-particle` | `κ`, `V_I`, complements, standard for one and two arcs, inner continuity | M5 | 400 |
| M8 | `spinor-diffeos` | half-densities with the phase, `R_g V_I = V_{gI}`, Hilbert–Schmidt families | M6, M7, Lib `diffeo-unitaries` | 350 |
| M9 | `spinor-mobius` | `SL(2,ℝ)` on `h`, complex linear, strongly continuous | M7 | 450 |
| M10 | `majorana-even-net` | the `LocalMobiusNet` | M2a, M2b, M7, M9 | 450 |
| M11 | `majorana-heat` | `X`, trace, strip unitary | M10 | 350 |
| M12 | `majorana-duality` | `haag`, two-arc duality, `additive` | M4, M7, M9, M10 | 350 |
| M13 | `majorana-implementers` | (D0) to (D3) | M3, M8, M12 | 300 |
| M14 | `split-rotation` | wave packets, absorption, rotation `R` | M6, M7 | 500 |
| M15 | `majorana-split` | Fock space of `h ⊕ h`, type I factor | M3, M12, M14 | 400 |
| M16 | `majorana-two-interval` | `E₁`, `E₂`, composition of expectations | M3, M12, M14 | 350 |
| M17 | `majorana-completely-rational` | assembly, `exists_chiral_example` | M10 to M16 | 150 |
| later | `majorana-odd-sector` | the odd part of `𝓕` as a charged sector of the even net, energies `n+1/2` summed over odd sets (goal L68, `briefs/l68.md` §9) | M10, M11 | – |

M1, M2a, M2b, M5, M6 are independent and can start together. The longest chain is M5 → M7 → M9 → M10 → M12 → M13, M15, M16 → M17.

**Milestones.** After M12: a non-trivial `LocalMobiusNet` with positive energy, Haag duality and strong additivity: M1, M2, M4, M5, M7, M9, M10, M12, about 3250 lines. After M13 and M15: `IsRationalVacuumNet` without `rigid`, which needs the index. After M17: the target.

**Useful without the rest.**
1. **M1.** Von Neumann's alternating projections are not in Mathlib as far as a search shows. With the key lemma they are the first use of its `StandardSubspace`. The same induction with symmetric powers should give duality for free Bose fields [guess].
2. **M2 with M3.** Fermionic Fock space and the Shale–Stinespring theorem. Useful for every free-fermion model, also on the lattice.
3. **M5.** Uniqueness for one-sided Fourier series on an arc, a small result for Mathlib. M6 is a second candidate.

**Riskiest step, and what was tested.** Before this study it was Haag duality. Its core is now proved [lean], and the statement is confirmed in a finite model [num]. What remains in M4 is the degree induction, that is bookkeeping with wedge vectors.
Now the riskiest step is M14, the absorption `T`, because I know no source for it. Two early tests, before M7:
- prove `exists_absorption` of `Statements.lean`. It is pure Hilbert space theory, about 150 lines [guess];
- prove M6 for one fixed diffeomorphism.
If `T` fails, `split` can use the truth `trace-class-implies-split` as a hypothesis, at the price of the claim "every hypothesis proved". The index would then need another `v`; it can be taken from the type I factor of the split.

## 7. Sources

Read, with locators:
- **Wassermann**, [math/9806031](https://arxiv.org/abs/math/9806031), `refs/virasoro/wassermann-9806031.pdf`: §3 pp. 9–11 (Segal's criteria, continuity); §13 pp. 19–20 (Araki duality); §14 pp. 20–21; §15 p. 21.
- **Böckenhauer**, [hep-th/9407079](https://arxiv.org/abs/hep-th/9407079), `refs/virasoro/bockenhauer-9407079.pdf`: §3.1 pp. 9–12 (Theorem 3.2 p. 10, parity Proposition 3.4 p. 11); Lemma 4.1 pp. 18–20.
- **Carpi, Kawahigashi, Longo (CKL)**, [0705.3609](https://arxiv.org/abs/0705.3609), `refs/virasoro/carpi-kawahigashi-longo-0705.3609.pdf`: Fermi nets p. 6; Theorem 5 p. 7; Proposition 8 p. 8; Lemma 10 p. 9.
- **Longo**, [math/0102196](https://arxiv.org/abs/math/0102196), `refs/virasoro/longo-subnets-0102196.pdf`: complete rationality p. 19; Lemma 22 pp. 19–20; Proposition 36 p. 26.
- **Longo, Xu**, [1712.07283](https://arxiv.org/abs/1712.07283): §3.1 p. 9: the free fermion net is strongly additive with `μ = 1`, with references, no proof there.
- **Tener**, [1608.02095](https://arxiv.org/abs/1608.02095): Theorem 2.10, Proposition 2.14 p. 9; Proposition 2.16, Corollary 2.17 p. 10. For the Hilbert–Schmidt bound it cites Segal 1981, Proposition 5.3 [ref].
- **Baumgärtel, Jurke, Lledó (BJL)**, [math-ph/0204029](https://arxiv.org/abs/math-ph/0204029): introduction pp. 2–3; Theorem 7.1 p. 27; expansion on the vacuum, appendix p. 28.
- **Dong, Xu (DX)**, [math/0411499](https://arxiv.org/abs/math/0411499), lattice nets: Proposition 3.6 p. 8 (strong additivity of the Bose part, quoted from a thesis); Proposition 3.11 p. 10 (conformal, strongly additive, split from trace class); Corollary 3.19 p. 14 (`μ = |Q*/Q|`).
- **Kawahigashi, Longo (KL2)**, [math/0407263](https://arxiv.org/abs/math/0407263), `refs/virasoro/kawahigashi-longo-framed-0407263.pdf`: Definition 2.6 p. 8 (holomorphic); Example 2.8 p. 9 (E₈ from the Hamming code).
- **Longo, Morinelli, Preta, Rehren**, [1806.04967](https://arxiv.org/abs/1806.04967), pp. 1–3 only: split of free massless fields from trace class.
- BDL and MTW as in `db/truths/examples.toml`.

Not opened, cited by the above or found by search: H. Araki, Publ. RIMS 6 (1970), [scan](https://ems.press/content/serial-article-files/41673) (only Lemma 4.8 and Remark 4.9, pp. 392–393, were read); G. Segal 1981; S. J. Summers, Normal product states for fermions and
twisted duality, CMP 86 (1982), [doi](https://doi.org/10.1007/BF01205664); C. D'Antoni, R. Longo, JFA 51 (1983), [doi](https://doi.org/10.1016/0022-1236(83)90018-6). Summers may contain a direct split proof for fermions and should be read before M14.

## 8. Open points

1. Settled: the independent review is `review-1.md`.
2. **Definitions for the database**: Fock representation, even part, even algebra, Majorana vector, arc subspace. Drafts elaborate. The general notions (M1, M2, M3, M5, M6) can go to `ForMathlib`.
3. `HasFiniteIndex` has only `refl`. M16 needs a composition lemma for `IsNormalExpectation`, or a direct proof for `E₂E₁`. The direct proof is shorter.
4. The descent of a strongly continuous representation from `SL(2,ℝ)` to the library's `PSL` and the match of its action with the `SU(1,1)` form are routine, but I did not test them in Lean.
5. For M8 the library's half-density unitary must be exposed with its formula. At present the theorem gives it by its properties; whether these suffice for M6 has to be checked first.
6. No finite two-interval index is computed, only a bound: the constant 1/4 shows index at most 4. That it is exactly 4 is [lit].
7. The example meets the hypotheses of the chiral case. It is no example for the full case, which needs a `CylinderNet` with an extension. The Ising net with its diagonal extension would be the next question.
