# Lean review of central-charge-diagnostic

Reviewer: Muse Wonder Full 1.0. Prover: GPT-6.2 Sol. Date: 2026-12-17.
Branch `t3/formalize-four-lean-modules`, Lean files of commit `51e381d`, reviewed at head `5305ae0`.
File: `lean/CftAnyons/Results/Limits/CentralChargeDiagnostic.lean`.
Definitions used, already verified: `Defs/LocalModeSystem.lean`, `Defs/Virasoro.lean`,
`Defs/StageComparison.lean`, `Defs/LatticeMode.lean`.

Verdict: PASS

## Semantics

Conventions. Brackets are commutators, and `IsMobiusWard`/`IsVirasoro` carry
`LieRing.ofAssociativeRing` explicitly, the same bracket — see the review of
`virasoro-limit` and `lean/scratch/ReviewLimits.lean`. The inner product is linear in
the second slot. Both outputs share the binders: `[l.NeBot]`, `M`, then the hypotheses
of `virasoro-limit.relations` in their order (`hW`, `hmix`, `𝒜`, `h𝒜`, `hloc`), then
`(c : ℤˣ → ℝ)`, `(hc : ∀ s, IsVirasoro ℂ (M.L s) ((c s : ℂ) • 1))`, then the fixed
chirality `s : ℤˣ`, `(ξ : M.dom)`, `(hξ : ‖(ξ : 𝓗)‖ = 1)`. So the charges for both
chiralities are fixed before `s` and `ξ` are chosen — this is what "the limit does not
depend on `ξ`" amounts to in the type — and no existence of `c` is re-asserted here.

The normalised lift, unfolded. Both statements `let`-bind
`ξhat i := ((‖M.lifts.lift i ξ‖⁻¹ : ℝ) : ℂ) • M.lifts.lift i ξ : H i`. When
`M.lifts.lift i ξ ≠ 0` this is `lift i ξ / ‖lift i ξ‖`: the scalar is the real inverse
cast to `ℂ`, and real-scalar action through that cast is the scalar action on `H i`
(checked in the probe file), so `‖ξhat i‖ = ‖lift i ξ‖⁻¹ * ‖lift i ξ‖ = 1` — a genuine
quotient, since the norm is a positive real. When the lift is `0`, Lean's convention
`(0 : ℝ)⁻¹ = 0` gives `ξhat i = 0 • 0 = 0`, exactly the extension the interface's type
comment records ("which is 0 when the lift is 0"), while the prose defines `ξ̂_i` only
for `lift i ξ ≠ 0`, "for all large `i`". The two readings give the same `Tendsto`
claims: `‖lift i ξ‖ → ‖ξ‖ = 1` (`lift-forms.norm`), so `‖lift i ξ‖ ≥ 1/2`, in
particular `≠ 0`, eventually along the nontrivial `l`; on that eventual set `ξhat` is
the prose's unit vector, and `Tendsto` along `l` does not see the remaining indices,
where Lean's value is the harmless `0`. If `hξ` failed with `ξ = 0` the sequence would
be identically `0` — excluded on both sides.

### Output `smeared`: `CftAnyons.LocalModeSystem.tendsto_inner_smearedBracket_one`

Interface, quoted (type): "`(hypotheses of virasoro-limit.relations, with [l.NeBot])
(c : ℤˣ → ℝ) (hc : ∀ s, IsVirasoro ℂ (M.L s) ((c s : ℂ) • 1)) (s : ℤˣ) (ξ : M.dom)
(hξ : ‖(ξ : 𝓗)‖ = 1) : Tendsto (fun i ↦ ⟪ξ̂ i, M.smearedBracket i s 1 (ξ̂ i)⟫_ℂ) l
(𝓝 ((c s : ℂ) / 2))`", with `ξ̂` as above; statement:
`⟨ξ̂_i, C^s_i(1) ξ̂_i⟩ → c^s / 2` for the constant test function `1`.

Lean, unfolded: the identical formula. `M.smearedBracket i s 1` takes
`(1 : C(UnitAddCircle, ℂ))`, the constant-one continuous map, as its smearing function;
the limit value `(c s : ℂ) / 2` is the cast of the real `c s` divided by `2` in `ℂ`
(equivalently `((c s / 2 : ℝ) : ℂ)` by cast arithmetic), so the limit is a real number
read in `ℂ`, as the statement's `c^s/2`. Agreement is then literal once `ξ̂` is read as
above; the `1/2` is the same `(2³ - 2)/12 = 1/2` cocycle value as in
`virasoro-limit.vacuum` (via `B ξ = (c s : ℂ)/12 • ξ` on `𝓓` and `6 * ∫ 1 = 6` for the
probability measure — see `local-average-limit`), not an independent normalisation.

*The three unused hypotheses.* The proof does not use `hmix`, `h𝒜` or `hloc`; in
`smeared` they are named `_hmix`, `_h𝒜`, `_hloc` (the set `𝒜` itself remains a binder
because their types mention it). They are the interface's hypotheses: the type field
says "(hypotheses of virasoro-limit.relations, with [l.NeBot])", and
`virasoro-limit.relations` takes exactly `hW`, `hmix`, `𝒜`, `h𝒜`, `hloc` in that order.
Dropping them would restate a registered output as a stronger theorem than the
interface promises its consumers; keeping them makes Lean neither weaker nor stronger
than the interface. The Lamport remark says the same in prose: given `c`, the argument
uses only the one chirality's data, and the mixed and coarse-locality hypotheses enter
only through the existence of `c`. (In `commutators` below they are passed through to
`smeared`, hence not underscored there.)

*Satisfiability.* The full hypothesis set of `smeared` is not vacuous. A hand check of
the degenerate model `ι = ℕ`, `l = atTop`, `H i = 𝓗 = ℂ`, `J i = id`, `Λ i = id`,
`dom = ⊤`, `lift i = subtype`, `N i = i + 1`, `R = 0`, `C = 1`, all densities `0`,
`a = 0`, `L = 0`, `c = 0`, `𝒜 = ∅`, `ξ = 1`: every `LocalModeSystem` field holds (the
modes of the zero density with `a = 0` are `0`, range `0` is eventual, `N i → ∞`),
`hW` and `hmix` are `0 = 0`, `hc` is `[0, 0] = 0`, `hloc` is vacuous, and `h𝒜` holds
because in dimension one every operator is a scalar. This model is a mathematical
witness checked against the field list, not a Lean construction; it shows the three
unused hypotheses do not secretly contradict the used ones, and that the theorem has
content at least at `c = 0`. Nothing in the statement is asserted for filters without
`NeBot` or for non-unit `ξ`, on either side.

### Output `commutators`: `CftAnyons.LocalModeSystem.tendsto_commutator_average`

Interface, quoted (type): "`(same hypotheses as smeared) : Tendsto (fun i ↦
-8 * Real.pi * Complex.I * s * ∑ r ∈ Finset.Icc 1 M.R, (r : ℂ) ^ 3 * ((M.N i : ℂ)⁻¹ *
∑ l' : ZMod (M.N i), ⟪ξ̂ i, ⁅h i s (l' + r), h i s l'⁆ (ξ̂ i)⟫_ℂ)) l (𝓝 (c s))`",
`h i s j := ((2 * Real.pi / M.N i : ℝ) : ℂ) • M.density i s j`; statement:
`c^s = -8πi s lim_i ∑_{r=1}^R r³ (1/N_i) ∑_{l'} ⟨ξ̂_i, [h^s_{i,l'+r}, h^s_{i,l'}] ξ̂_i⟩`
with `h^s_{i,j} = (2π/N_i) ℓ^s_{i,j}`.

Lean, unfolded: the same formula, with `h` `let`-bound as
`h i (j : ZMod (M.N i)) := ((2 * Real.pi / M.N i : ℝ) : ℂ) • M.density i s j` (the
chirality `s` is the fixed outer one, so Lean's `h i j` is the interface's `h i s j`),
and the limit `𝓝 ((c s : ℂ))`. The points that need an explicit answer:

- *The scalar `2π / N`.* `(2 * Real.pi / M.N i : ℝ)` divides in `ℝ` by `(M.N i : ℝ)`,
  then casts to `ℂ` and acts on the operator `density i s j`. Since `M.N i ≥ 1` (the
  structure's `NeZero` field), this is a genuine quotient, and cast-then-smul is the
  real scalar multiple `(2π/N_i) ℓ^s_{i,j}` (probe file). No `N i = 0` junk value can
  occur; likewise `(M.N i : ℂ)⁻¹` in the average is the inverse of a nonzero cast.
- *The prefactor and casts.* The summand is prefixed by
  `-8 * (Real.pi : ℂ) * Complex.I * ((s : ℤ) : ℂ)` (associated to the left, all in
  `ℂ`): `π` enters by the real-to-complex cast, `Complex.I` is the imaginary unit, and
  `s` enters as `((s : ℤˣ) : ℤ)` coerced to `ℂ`, i.e. `(1 : ℂ)` or `(-1 : ℂ)`. That is
  `-8π i s` with the sign as written. Cross-check against the phase expansion:
  `(e^{iθ} - 1)³ ≈ (iθ)³ = -iθ³` with `θ = 2πsd/N` gives, per site and offset `d`, the
  coefficient `-i (2π)³ s³ d³ / N³` on `[ℓ, ℓ]`, i.e. `-2π i s d³ / N` on `[h, h]`
  after `[ℓ, ℓ] = (N/2π)² [h, h]` and `s³ = s`; against the averaged `(1/N) ∑_t` this
  is the file's `phaseCoeff → -2π I s d³`, the pairs `d = ±r` double it to
  `-4π I s r³`, and the outer `2` from `smeared`'s `c/2` gives `-8`. The signs in
  `tendsto_phaseCoeff` and `sum_signedOffsets` are the ones this computation predicts,
  including `(i s)³ = -i s` for `s = ±1`. `(r : ℂ)` is the cast of `r : ℕ` (the `Icc 1 M.R` is a finset of
  naturals, `M.R : ℕ`), cubed in `ℂ`; equal to `((r : ℝ) : ℂ)^3`, i.e. the real `r³`.
- *The range of `r` and `R = 0`.* `∑ r ∈ Finset.Icc 1 M.R` runs over `1 ≤ r ≤ R`
  inclusive at both ends; `r = 0` is excluded (its term would be `0` anyway, by the
  `r³` factor and by `[h_t, h_t] = 0`). For `R = 0`, `Icc 1 0 = ∅`, the whole
  expression is identically `0`, and the theorem then says the constant sequence `0`
  tends to `(c s : ℂ)` along the nontrivial `l` — i.e. it forces `c s = 0` under the
  hypotheses. That is consistent, not contradictory: at `R = 0` the bound of
  `local-average-limit` gives `C^s_i(1) = 0` eventually, so `smeared` gives `c s / 2 = 0`.
  The Lamport remark records the same ("for `R = 0` the sums are empty and `c^s = 0`").
  Both sides thus make the same, correct, degenerate assertion.
- *The shift `t + r`.* The inner sum is over `t : ZMod (M.N i)` (the statement's `l'`),
  and `h i (t + r)` adds `(r : ZMod (M.N i))`, the cast of the natural `r`, in the
  cyclic group — the same element as `((r : ℤ) : ZMod (M.N i))` (probe file), and the
  site `l' + r` of the statement, taken mod `N_i`. The bracket order is
  `⁅h i (t + r), h i t⁆ = h_{t+r} h_t - h_t h_{t+r}` applied to `ξhat i`, matching
  `[h^s_{i,l'+r}, h^s_{i,l'}]`; reversing it would flip the sign of every summand and
  is not what either side says. The average `(M.N i : ℂ)⁻¹ * ∑ t, …` divides by the
  number of sites (the cast of the cardinality of `ZMod (M.N i)`), once per offset `r`,
  inside the `r`-sum, as written in the statement's `(1/N_i) ∑_{l'}`.

Both directions: same binders and hypotheses as `smeared`, same summand after the
`let`s are unfolded and the casts read as above, same limit `(c s : ℂ)`. It is an
implication only, as the interface notes: convergence of the averages is concluded,
not assumed, and nothing conversely recovers the hypotheses.

## Refactored

Nothing. The registered statements match as written, and the private machinery
(`unitLift`, `scaledDensity`, `commutatorAverage`, `phaseCoeff`, `signedOffsets`) is
used and correctly `private`.

## Left as is, with the reason

- The three unused hypotheses of `smeared` (underscored there): they are the
  interface's, as argued above; removing them is a decision for the orchestrator and
  the interface, not for this review.
- `norm_unitLift_le` states only `‖unitLift ξ i‖ ≤ 1` although equality holds when the
  lift is nonzero: the `≤` form is what the two estimates consuming it need, and the
  equality case split is already in its proof. No consumer is misled, since
  `unitLift` is private.
- The eight-line derivation of `⁅L s 2, L s (-2)⁆ = (4 : ℂ) • L s 0 + (1/2) • ((c s : ℂ) • 1)`
  duplicates the one in `VirasoroLimit.lean` (see that review: a shared lemma would be
  a public declaration no database entry names).
- `volume` on `UnitAddCircle` is identified with `haarAddCircle` inline once
  (`hvol`), duplicating the private lemma in `LocalAverageLimit.lean`, which cannot be
  imported as it is `private`; two lines, left.
- Imports are the DAG predecessor plus three narrow non-public Mathlib imports
  (`Deriv.Slope` for the phase limit, `ExpDeriv`, `Data.Int.Interval`), each used;
  no `erw`, `@[simp]`, `sorry` or `native_decide` (also gate-checked).
