# Lean review of central-term-scalar

Reviewer: Muse Wonder Full 1.0. Prover: GPT-6.2 Sol. Date: 2026-12-17.
Branch `t3/formalize-four-lean-modules`, Lean files of commit `51e381d`, reviewed at head `5305ae0`.
File: `lean/CftAnyons/Results/Limits/CentralTermScalar.lean`.
Definitions used, already verified: `Defs/LocalModeSystem.lean` (including
`LocalModeSystem.CoarselyLocal`), `Defs/StageComparison.lean`, `Defs/Virasoro.lean`.

Verdict: PASS

## Semantics

Conventions. `(Y i)†` is `ContinuousLinearMap.adjoint` (which needs the completeness in the
context, present on both sides); `star T` for operators is the same adjoint
(`ContinuousLinearMap.star_eq_adjoint`). `*` on `𝓗 →L[ℂ] 𝓗` is the ring multiplication,
i.e. composition `(X * Y) ξ = X (Y ξ)`; `⁅·, ·⁆` is the commutator, and `IsMobiusWard`
carries `LieRing.ofAssociativeRing` explicitly, the same bracket — see the bracket
paragraph and the `example`s in `lean/scratch/ReviewLimits.lean` recorded in the review of
`local-average-limit`. `M.CoarselyLocal A` unfolds to: a closed `I : Set UnitAddCircle`
with `I ≠ univ`, approximants `B i` with `BddAbove (range fun i ↦ ‖B i‖)` (a finite uniform
bound), strong convergence `J i (B i (Λ i ξ)) → A ξ` and `J i (star (B i) (Λ i ξ)) →
star A ξ` for every `ξ`, and eventually in `i`: `Commute (B i) (density i s j)` for every
`s` and every site `j` whose `R`-neighbourhood sites `k` (by `(j - k).valMinAbs.natAbs ≤ R`,
the cyclic distance) all satisfy `ZMod.toAddCircle k ∉ I`. That is db: `coarsely-local`
verbatim (an already verified definition; I record the unfolding because both outputs use it).

### Output `commute_limit`: `CftAnyons.mul_comm_of_tendsto_weak_of_tendsto_strongStar`

Interface, quoted (type): "`{ι 𝓗} {l : Filter ι} [l.NeBot] [Hilbert space 𝓗]
(X Y : ι → 𝓗 →L[ℂ] 𝓗) (X₀ Y₀) (hX : ∀ η ξ, Tendsto (fun i ↦ ⟪η, X i ξ⟫_ℂ) l
(𝓝 ⟪η, X₀ ξ⟫_ℂ)) (hXb : ∃ K, ∀ᶠ i in l, ‖X i‖ ≤ K) (hY : ∀ ξ, Tendsto (fun i ↦ Y i ξ) l
(𝓝 (Y₀ ξ))) (hY' : ∀ ξ, Tendsto (fun i ↦ (Y i)† ξ) l (𝓝 (Y₀† ξ))) (hc : ∀ᶠ i in l,
X i * Y i = Y i * X i) : X₀ * Y₀ = Y₀ * X₀`"; statement: `X_i → X` weakly with eventually
bounded norms, `Y_i → Y` and `(Y_i)* → Y*` strongly, eventual commutation, hence `XY = YX`.

Lean, unfolded: the identical formula. The asymmetry the statement makes is preserved
hypothesis by hypothesis: `X` is the weakly convergent family (`hX`, convergence of all
matrix coefficients `⟪η, X i ξ⟫_ℂ`, `η ξ` outside the `Tendsto`, inner product linear in the
second slot) and the only one with a norm hypothesis (`hXb`, one real `K` — its type is
forced by `‖X i‖ ≤ K` — with `∀ᶠ i` inside the existential, so the bound is eventual but
the constant is fixed before `i`); `Y` is the strongly convergent family, for itself
(`hY`) and separately for its adjoints (`hY'`), with no norm hypothesis on `Y` at all —
in particular Lean does not assume strong convergence of `X`, nor weak convergence plus a
bound for `Y`, which would be different theorems (`Y` strongly convergent with no uniform
bound is usable here because for each fixed vector the proof only meets `‖Y i ξ - Y₀ ξ‖`).
`hc` is eventual equality in the operator ring, and the conclusion is `X₀ * Y₀ = Y₀ * X₀`
in that order. `[l.NeBot]` is present on both sides and is essential: along `⊥` every
`Tendsto` and `∀ᶠ` hypothesis is vacuous, so a noncommuting pair `X₀, Y₀` would satisfy
all hypotheses with `X i = Y i = 0`, and the conclusion would be false; keeping `NeBot` is what makes
the two the same (true) statement; the proof's final `tendsto_nhds_unique` is exactly
where it is spent. Edge cases: a negative `K` makes `hXb` unsatisfiable under `NeBot`
(an eventual set is nonempty and norms are nonnegative), equally on both sides;
`𝓗 = 0` is trivial; `hc` for all `i` is a special case of eventual. Both directions are
literal after these readings: no hypothesis is strengthened or dropped, and the roles of
the two families are not interchanged.

### Output `scalar`: `CftAnyons.LocalModeSystem.exists_central_scalar`

Interface, quoted (type): "`[l.NeBot] (M) (s : ℤˣ) (hW : IsMobiusWard ℂ (M.L s))
(𝒜 : Set (𝓗 →L[ℂ] 𝓗)) (h𝒜 : ∀ T, (∀ A ∈ 𝒜, T * A = A * T) → ∃ z : ℂ, T = z • 1)
(hloc : ∀ A ∈ 𝒜, M.CoarselyLocal A) : ∃ b : ℝ, ∀ ξ : M.dom,
((⁅M.L s 2, M.L s (-2)⁆ - (4 : ℂ) • M.L s 0) ξ : 𝓗) = ((6 * b : ℝ) : ℂ) • (ξ : 𝓗)`";
statement: with a set `W` of coarsely local operators whose commutant is `ℂ 1`,
`(1/6)([L^s_2, L^s_{-2}] - 4L^s_0) = b^s 1` on `𝓓` for a real `b^s`.

Lean, unfolded: the identical formula, with `hW` the explicit-instance Möbius Ward
proposition as in `local-average-limit`. Agreement:

- *The commutant condition.* `h𝒜` quantifies over all `T : 𝓗 →L[ℂ] 𝓗` and asks: if
  `T * A = A * T` for every `A ∈ 𝒜` (multiplication = composition, both orders named),
  then `∃ z : ℂ, T = z • 1`, where `1` is the identity continuous linear map and `z • 1`
  is the scalar operator. That is "the commutant of `𝒜` is `ℂ 1`" with no closure,
  algebra or `*` condition on `𝒜` added — `𝒜` is an arbitrary `Set`, as is `W`. Note the
  direction: commuting with `𝒜` forces scalar; the converse (scalars commute) is neither
  asserted nor needed on either side. `hloc` says every member of that same set is
  coarsely local; there is no existential "there is a set" inside the theorem — `𝒜` is a
  parameter, matching the statement's "let `W` be a set … such that".
- *Reality and the factor `6`.* The conclusion existentially quantifies `b : ℝ` first,
  then says for all `ξ : 𝓓` that `((⁅L s 2, L s (-2)⁆ - (4 : ℂ) • L s 0) ξ : 𝓗) =
  ((6 * b : ℝ) : ℂ) • (ξ : 𝓗)`: `6 * b` is computed in `ℝ`, then cast to `ℂ` (a real
  scalar, imaginary part `0`), and acts on the vector `(ξ : 𝓗)`. Dividing by `6` in `ℂ`
  gives `(6 : ℂ)⁻¹ • (left side) = (b : ℂ) • (ξ : 𝓗)` (since `(6 : ℂ)⁻¹ * ((6 * b : ℝ) : ℂ)
  = (b : ℂ)` by cast arithmetic), which is the statement's `(1/6)(…) = b 1` evaluated at
  every `ξ ∈ 𝓓` and read in `𝓗`; conversely multiplying the statement's identity by `6`
  gives the Lean form. So the `6` is the same normalisation as `B^s = (1/6)(…)` in
  `local-average-limit.limit`, not `b` rescaled by hand, and reality is in the type of
  `b`, not an extra assertion about a complex number. The statement is on `𝓓` only
  (pointwise on subtype elements, equality in `𝓗` after coercion): it does not claim an
  operator equality in `B(𝓗)`, on either side.
- *Edge cases and satisfiability.* `𝒜 = ∅` makes `h𝒜` say every operator is a scalar,
  which holds only in dimension `≤ 1`, and `hloc` vacuous; in dimension `≥ 2` that choice
  of `𝒜` simply cannot supply `h𝒜`, on both sides equally. The joint hypotheses are not
  vacuous as a scheme: in dimension `1`, for instance, `h𝒜` holds for `𝒜 = ∅` since every
  operator on `ℂ` is `(T 1) • 1`. If `𝓗 = 0` (hence `𝓓 = {0}`) the conclusion holds for
  every `b`; elsewhere density gives a nonzero `ξ ∈ 𝓓` and `b` is forced. The proof
  realises exactly this split (the `ξ = 0` case is discharged pointwise, and a nonzero
  `ξ` yields reality of the scalar `z` with `B = z • 1` from the Hermitian form identity
  `inner_central_im_eq_zero`, which uses the adjoint input `inner_L_neg` at `m = 2, -2, 0`
  only). Nothing about `𝒜` being an algebra, self-adjoint or generating `B(𝓗)` is
  assumed anywhere.

## Refactored

- The cast identity in `exists_central_scalar` is now the term
  `(Complex.ofReal_pow ‖(ξ : 𝓗)‖ 2).symm` instead of `by push_cast; rfl`
  (`CentralTermScalar.lean:223`). Nothing else; a fresh build of the file shows no
  linter warnings.

## Left as is, with the reason

- `CftAnyons.mul_comm_of_tendsto_weak_of_tendsto_strongStar` is a general fact living in
  a `Results` file rather than `ForMathlib`: it is a registered module output under that
  name, so moving it would break the interface's `lean` field; that is the database's
  decision, already accepted.
- The `BddAbove` component of `CoarselyLocal` is destructured away unused
  (`exists_smearedBracket_commute`): the Lamport remark already records that
  `sup_i ‖A_i‖ < ∞` is not used, and the definition is verified, so neither the
  hypothesis nor the discard is this review's to change.
- The duplicated private `norm_inner_apply_le` (also in `LocalAverageLimit.lean`): see
  that review; no new public declaration for a three-line composite of two Mathlib lemmas.
- `commute_central_limit` divides out `a = 6 * ∫ g` via `smul_right_inj ha`; the
  nonvanishing of `∫ g` for the constructed bump is proved inside
  `exists_smearedBracket_commute`, so no division by zero is hidden in a junk value.
  The three `change` tactics unfold `∫ (f : ℂ)`-forms and inner-product normals forms
  only. Imports: the one DAG input plus narrow `Mathlib.Analysis.Normed.Group.AddCircle`
  for `dist` on the circle, both used; no `erw`, `@[simp]`, `sorry` or `native_decide`
  (also gate-checked).
