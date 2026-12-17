# Lean review of local-average-limit

Reviewer: Muse Wonder Full 1.0. Prover: GPT-6.2 Sol. Date: 2026-12-17.
Branch `t3/formalize-four-lean-modules`, Lean files of commit `51e381d`, reviewed at head `5305ae0`.
File: `lean/CftAnyons/Results/Limits/LocalAverageLimit.lean`, with
`lean/CftAnyons/ForMathlib/DensePointwiseLimit.lean`.
Definitions used, already verified: `Defs/LocalModeSystem.lean`, `Defs/LatticeMode.lean`,
`Defs/StageComparison.lean`, `Defs/Virasoro.lean`.

Verdict: PASS

## Semantics

Conventions. The section variables are `{ι} {l : Filter ι} {H : ι → Type*}` with Hilbert-stage
instances and `{𝓗}` a Hilbert space, all complete, and `(M : LocalModeSystem l H 𝓗)` explicit.
`ℤˣ` is the unit group of `ℤ`, so `s : ℤˣ` coerces to `(s : ℤ) ∈ {1, -1}`; `M.R : ℕ` is cast to
`ℝ` where it multiplies reals, `M.C : ℝ` with `0 < M.C`. `M.dom` is the dense submodule `𝓓`,
`M.S.J i : H i →ₗᵢ[ℂ] 𝓗` is `Emb i`, `M.S.Λ i : 𝓗 →L[ℂ] H i` is its adjoint `Cmp i`
(`StageEmbedding.Λ_eq_adjoint`), and `M.lifts.lift i` is `lift i`. Every `⁅x, y⁆` in a ring is
the commutator `x * y - y * x` (`Ring.lie_def`); there is no global `LieRing` instance on
`Module.End ℂ 𝓓` or on `H i →L[ℂ] H i` (synthesis fails), which is why `IsMobiusWard` below
carries `LieRing.ofAssociativeRing` and `LieAlgebra.ofAssociativeAlgebra` explicitly. That
`LieRing`'s bracket is the same ring `Bracket` (Mathlib's
`LieRing.of_associative_ring_bracket` is `rfl`), so the explicit-instance bracket and the
ambient bracket in the same statements are one function; I checked both equalities and the
resulting unfolded form of `IsVirasoro` as `example`s in `lean/scratch/ReviewLimits.lean`
(not part of the library). The smeared bracket (db: `smeared-bracket`) unfolds to
`∑ j, ∑ k, (g (ZMod.toAddCircle k) * (stdAddChar (((s : ℤ) : ZMod (N i)) * (j - k)) - 1) ^ 3) •
⁅density i s j, density i s k⁆`. Here `ZMod.toAddCircle k` is the point `k/N i` of the circle
(Mathlib: it sends `j mod N` to `j / N mod 1`), and `ZMod.stdAddChar ((m : ℤ) : ZMod N) =
exp (2πi m / N)` (`ZMod.stdAddChar_coe`, checked in the probe file), so with the site `k`
playing the role of the database's `l` the phase is `ρ_{N i} ^ (s * (j - k))` with the sign and
the argument `j - k` as written in the definition, and the power is `3`.

### Output `bound`: `CftAnyons.LocalModeSystem.norm_smearedBracket_le`

Interface, quoted (type): "`(M : LocalModeSystem l H 𝓗) (s : ℤˣ) : ∀ᶠ i in l, ∀ g :
C(UnitAddCircle, ℂ), ‖M.smearedBracket i s g‖ ≤ 4 * M.R * M.C ^ 2 * (2 * Real.pi * M.R) ^ 3 *
‖g‖`"; statement: for all large `i` and every `g`, `‖C^s_i(g)‖ ≤ K ‖g‖_∞` with
`K = 4RC²(2πR)³`.

Lean, unfolded: the identical formula, with `‖·‖` the operator norm on `H i →L[ℂ] H i` and on
`C(UnitAddCircle, ℂ)` the sup norm. The order is `∀ᶠ i in l` outside and `∀ g` inside:
one `l`-large threshold of stages works for all `g` at once. This is strictly the interface's
order (the Lamport remark records "the threshold in bound does not depend on `g`"); the
reversed order `∀ g, ∀ᶠ i` would be weaker and is not what either side says. The constant
associates as `(((4 * ↑R) * C ^ 2) * (2 * π * ↑R) ^ 3) * ‖g‖`, i.e. `K * ‖g‖` with the cube on
`(2πR)` and the square on `C`, as in the statement; the proof's private `bracketBound` is the
same term without the final `* ‖g‖`. Both directions are then literal: same hypotheses
(none beyond `M`), same conclusion. Edge cases: no `[l.NeBot]` on either side, so for
`l = ⊥` both are vacuous; `R = 0` gives `K = 0` and the bound asserts the smeared bracket is
eventually `0`, which is the true content there (range `0` kills `j ≠ k` terms and the phase
`kills j = k` terms); `g = 0` gives `0 ≤ 0`. No division occurs, so nothing is a junk value.

### Output `lattice_third_diff`: `CftAnyons.LocalModeSystem.smearedBracket_fourier`

Interface, quoted (type): "`(M) (s : ℤˣ) (k : ℤ) : ∀ᶠ i in l, M.smearedBracket i s
(fourier (s * k)) = ((Δ_[1])^[3] (fun m : ℤ ↦ ⁅M.mode i s m, M.mode i s (k - m)⁆)) 0`";
statement: for each `k` and all large `i`, `C^s_i(g_k)`, `g_k(x) = e^{2πi skx}`, is the third
difference at `m = 0` of `m ↦ [L^s_{i,m}, L^s_{i,k-m}]`.

Lean, unfolded: the identical formula. Three points need an argument. (i) *Quantifier order:*
`k` is bound before `∀ᶠ i`, on both sides, so the threshold may depend on `k`. Lean in fact
proves the equality for every `i` (`Eventually.of_forall`), which implies the stated
`∀ᶠ` form for every filter; stronger in form, never weaker, and the Lamport remark says the
same. (ii) *The character:* `fourier (↑s * k)` is `fourier` at the integer `(s : ℤ) * k`, and
`fourier n (x : UnitAddCircle) = exp (2πi n x)` (`fourier_coe_apply` at `T = 1`, checked in
the probe file), so it is `g_k` with the plus sign and the index `s * k`, and the proof's
`fourier_toAddCircle` (its value at site `t` is `stdAddChar ((s * k : ZMod N) * t) =
exp (2πi s k t / N)`) matches `g_k(t / N)`. (iii) *Step and base point:* `Δ_[1]` is
`fwdDiff 1`, `(Δ_[1] f) m = f (m + 1) - f m`, iterated three times as a function and then
applied at `0`; the probe file expands it to `f 3 - 3 * f 2 + 3 * f 1 - f 0`, the forward
difference of the database with step `1`. `M.mode i s m` is `latticeMode (density i s)
(s : ℤ) (a i s) m`, the lattice mode. Edge cases: `k = 0` is the constant character `1` and
is included; `N i = 1` makes both sides collapse to phase-`0` sums, with no excluded stage
on either side.

### Output `limit`: `CftAnyons.LocalModeSystem.exists_tendsto_smearedBracket`

Interface, quoted (type): "`[l.NeBot] (M) (s : ℤˣ) (hW : IsMobiusWard ℂ (M.L s)) : ∃ B :
𝓗 →L[ℂ] 𝓗, ‖B‖ ≤ 4 * M.R * M.C ^ 2 * (2 * Real.pi * M.R) ^ 3 / 6 ∧ (∀ ξ : M.dom, B ξ =
(6 : ℂ)⁻¹ • ((⁅M.L s 2, M.L s (-2)⁆ - (4 : ℂ) • M.L s 0) ξ : 𝓗)) ∧ ∀ (g) (η ξ : 𝓗), Tendsto
(fun i ↦ ⟪η, ((M.S.J i).toContinuousLinearMap ∘L M.smearedBracket i s g ∘L M.S.Λ i) ξ⟫_ℂ) l
(𝓝 (6 * (∫ x, g x) * ⟪η, B ξ⟫_ℂ))`"; statement: for nontrivial `l` and Möbius Ward `L^s`, the
operator `B^s = (1/6)([L^s_2, L^s_{-2}] - 4L^s_0)` on `𝓓` extends to `B̂` with `‖B̂‖ ≤ K/6`,
and `Emb i C^s_i(g) (Emb i)* → 6 (∫_𝕋 g) B̂` weakly, integrals for Haar measure of total
mass `1`.

Lean, unfolded: the identical formula, with `hW` the explicit-instance
`@IsMobiusWard ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
LieAlgebra.ofAssociativeAlgebra (M.L s)`, i.e. `∀ i ∈ ({-1, 0, 1} : Set ℤ), ∀ n,
(L i)(L n) - (L n)(L i) = ((i : ℂ) - n) • L (i + n)` in `Module.End ℂ 𝓓` — by the bracket
paragraph above exactly the commutator form the interface's `IsMobiusWard ℂ (M.L s)` means,
since that text has no ambient instance to elaborate against and the only available one is
the commutator. Agreement, point by point:

- *The extension clause.* Lean asserts existence of one `B : 𝓗 →L[ℂ] 𝓗` with `‖B‖ ≤ K / 6`
  (the same `K`, divided by `6` last) and `B ↑ξ = (6 : ℂ)⁻¹ • ↑((⁅L 2, L (-2)⁆ - (4 : ℂ) • L 0) ξ)`
  for `ξ : 𝓓`, where the bracket and `•` are in `Module.End ℂ 𝓓`, the result is coerced
  `𝓓 → 𝓗`, and `(6 : ℂ)⁻¹ •` then acts in `𝓗`. That is `B̂ ξ = B^s ξ` for `ξ ∈ 𝓓` (the
  private `centralCoeff`, which puts `(6 : ℂ)⁻¹ •` inside `End 𝓓` before applying, gives
  the same vector since coercion commutes with scalar multiplication). Uniqueness is
  neither stated nor needed on either side; density of `𝓓` makes `B` unique if one wants it.
- *The integral.* `∫ x, g x` is integration against `volume` on `UnitAddCircle = AddCircle 1`.
  Mathlib's `AddCircle.volume_eq_smul_haarAddCircle` gives `volume = ENNReal.ofReal T •
  haarAddCircle` with `haarAddCircle` a probability measure; at `T = 1` the factor is `1`,
  so the measure is the Haar probability measure, total mass `1`. The probe file checks
  `volume univ = 1` and `∫ (1 : ℂ) = 1`. So `∫_𝕋 g` has neither a `2π` nor a length factor,
  and `∫ fourier n = δ_{n 0}` (the file's `integral_fourier`), as the statement presupposes.
- *The weak limit.* `(J i).toContinuousLinearMap ∘L C^s_i(g) ∘L Λ i` is
  `Emb i C^s_i(g) (Emb i)*` because `Λ i = ((J i).toContinuousLinearMap)†`, composition in
  that order; the limit value is `(6 * ∫ g) * ⟪η, B ξ⟫_ℂ` in `ℂ`, the inner product linear
  in the second slot. The quantifiers are `∀ g ∀ η ξ` outside the `Tendsto`, pointwise in
  `(g, η, ξ)` with no uniformity asserted, matching the weak operator topology reading of
  the statement. The factor is `6 * (∫ g)`, multiplying the whole inner product; at
  `g = fourier (s * k)` this is `6 δ_{k 0}` times it, since `(s : ℤ) * k = 0 ↔ k = 0`.
- *Both directions.* Hypotheses: `[l.NeBot]`, `M`, `s`, `hW` — no more, no less. The
  interface's `IsMobiusWard ℂ (M.L s)` is an abbreviation for the explicit-instance
  proposition (there is no other candidate), and the conclusion is term-for-term the Lean
  conclusion after the measure and adjoint identifications above. Edge cases: `𝓗 = 0`
  forces `B = 0` and all limits `0 = 0`; `R = 0` forces `‖B‖ ≤ 0`, consistent with the
  smeared brackets being eventually `0`; `g` with `∫ g = 0` has limit `0`, including all
  nonconstant characters; dropping `NeBot` would make the conclusion false in general
  (the Lamport remark's unbounded-`B` example over an empty index set), and Lean keeps it.

## Refactored

- `smearLinear_apply` is now also used in the `zero` case of `hpoly`, replacing an inline
  `show … from rfl` term (`LocalAverageLimit.lean:310`). Nothing else: the private API
  (`bracketBound`, `smearLinear`, `centralCoeff`) is correctly `private`, the three
  registered statements needed no form change, and a fresh build of the file shows no
  linter warnings.

## Left as is, with the reason

- The explicit `@IsMobiusWard … LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra`
  in the registered statement, rather than a file-local instance as `Defs/Virasoro.lean`
  suggests: restating registered outputs and the verified inputs they match
  (`ward-cubic`, `bracket-differences`) is out of this review's scope, and the explicit
  form is unambiguous where a local instance would be invisible to a reader of the
  theorem alone. There is no diamond: no competing `LieRing` instance synthesizes.
- The `change` tactics (seven in this file) all unfold the file's own private `let`/`def`s
  (`bracketBound`, `smearLinear`, `Φ`, `T i`); none papers over a missing lemma, and
  replacing them by `show` would be churn.
- `norm_inner_apply_le` is duplicated privately in `CentralTermScalar.lean`. Mathlib has
  the two ingredients (`norm_inner_le_norm`, `le_opNorm`) but not the composite; a
  three-line private lemma in each file is preferable to a new public declaration that
  no database entry names. The natural home would be a new `ForMathlib` file, which is
  not among the files this review owns.
- `DensePointwiseLimit.lean` is left unchanged: `Dense.tendsto_nhds_const_of_eventually_dist_le`
  is general, in the Mathlib namespace `Dense`, and its `0 ≤ K` hypothesis is used
  (to divide by `K + 1`-scale quantities without a case split). Its public import of
  `Mathlib.Tactic.Linarith` matches the project's files (for example `Defs/Virasoro.lean`
  publicly importing `Mathlib.Tactic.Ring`).
- No `erw`, no `@[simp]` additions, no `sorry`/`axiom`/`native_decide` (also
  gate-checked); imports are the module's DAG inputs plus the narrow
  `Mathlib.Analysis.Normed.Operator.Extend` for `extendOfNorm`, each used.
