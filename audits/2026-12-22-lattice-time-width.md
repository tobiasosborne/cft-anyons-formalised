# Review of the design of lattice-time-width

**ACCEPT WITH CHANGES.** No blocker, no major, one minor, five nits.

Reviewer: Claude Opus 5.6, 2026-12-22, independent of the design. Object: `modules/lattice-time-width/proposal.md` and
`scratch/clock/lv/TW.lean`. Source: cft-anyons `a19ec78`, `research/physical-time.md` (L57) §4 and its review.

`band` and `width` are true as stated, by a paper proof with all constants (§2). They are not proved in Lean. The three claims of the
proposal hold: the last polar step is not needed, `η_k → 0` and `η_k c_k → ∞` suffice for positive widths, and no bound on the cutoff
energies enters.

## 1. Findings

1. **minor**, `width` and `inverse_cells`: the represented averages of L57 §4 are dropped without being said. The source proves (4) also
   for `σ(e^{it h_k})`: "For the represented operators the difference on a fixed vector is bounded by the norm of its 1 − Q_k part".
   `IsTimeResolution` speaks only of `j_k e^{itB_k} j_k*`. *Repair:* add an output `represented`: for `g ∈ {f, f̄}` and every `ζ ∈ G`,
   `σ_k(∫ η⁻¹ g(t/η) e^{it h_k} dt) ζ → J J* ζ`. By `rep_emb` it agrees with the actual average on `ran j_k`, and on
   `(1 - j_k j_k*) ζ`, which tends to 0 by `emb_step` and `dense_emb`, its norm is at most `‖f‖₁`. It holds for every time resolution of a
   vacuum scaling limit, so it fits better in `scaling-limit-products`. If it is left out, say so under Consequences.
   `averaged` already covers products of represented averages on `J H`, so no consumer in L94 is affected.
2. **nit**, "It has the same proof with `e^{-ηB}`" (heats at `1/n_k`, openly left out): right for the ring, but not from the output
   `band`, which is about averages. The represented heats also need a uniform bound at all punctures, as in
   `lattice-ring-heat.shift`. Say that L57 §4 stays partly covered.
3. **nit**, "A finite spin tower does not say this": true, but `spin-tower-repad.repad` can supply it. Repadding leaves the energy on
   the code at most `c_k` and makes the padding as large as one likes. So the route of the source is also open; it is only longer.
4. **nit**, table of `band`: it omits hypotheses that the draft has and the proof uses. These are `E*E` a projection, `e^{itQ} E = E U(t)`,
   `X` injective with `0 ≤ X ≤ 1`, `‖Λ‖ ≤ 1`, and `B`, `Q` self-adjoint. The interface needs them, and `f` integrable in `width`.
5. **nit**, `hn : 2 ≤ T.n 0` is not needed in `width` or `inverse_cells`: `n_k = 2^k n_0 ≥ 2` for `k ≥ 1`, and only late stages count.
   Harmless, since `ready` supplies it.
6. **nit**, `concrete-time-resolution` and `program-polar-step` stay verified but have no consumer on this line. The entry L57 in
   `roadmap.toml` should name `short-time-band` and say so.

## 2. Question 1: the two statements

**`band`.** Put `F(y) = ∫ f(u) e^{iuy} du`. For `η > 0` the average of `e^{itB}` is `F(ηB)`. The distance in operator norm is at most

`2 sup_{y ≥ ηg} |F(y)| + ∫ |f(u)| min(2, εη|u|) du + 2 ε ‖f‖₁`.

- Off the band: `(ran W)^⊥` is invariant because `B` is self-adjoint, and `B ≥ g` there. This gives the first supremum.
- On the band: `‖BW - WQ‖ ≤ ε` by invariance and the form bound, so `‖e^{itB} W - W e^{itQ}‖ ≤ ε|t|`.
- Off the code: `ran E` is invariant under all `e^{itQ}`, so its complement `ker E*` is too, and `Q ≥ g` there. This is the second supremum.
- On the code: `F(ηQ) E E* = E (avg U) E*`. Replacing `W E` by `Λ` on both sides costs `2 ε ‖f‖₁`, as both are contractions.

The supremum tends to 0 by Riemann–Lebesgue for every integrable complex `f`. The integral tends to 0 with `ε`, uniformly in `η ≤ 1`, by
dominated convergence. So `ε` and `S` depend on `f` and `ρ` only, as the order of quantifiers says.

Edge cases, all fine: `f` neither real nor positive nor compactly supported; `E = 0`, `E` onto, or `W` onto (the matching term is
absent); `g ≤ 0` is excluded by `0 < S ≤ ηg` and `η > 0`; `P = E*E` need not be assumed to commute with `X`, the intertwining gives
it; `X` injective makes `U(t)` unitary and strongly continuous, so the integral on the right is a true Bochner integral.

**`width`.** `band` is needed only for late `k`, so small stages do not matter. Then `‖j_k Λ_k - J P_k‖` is at most the tail of the summable
errors (`vector-limit.tower` with `m = k`; its `J` is the given one by `tendsto_emb`). Hence `Λ_k* j_k* ζ → J* ζ` in norm, the average of `U`
at width `η_k → 0` tends to `(∫ f) · 1 = 1` strongly, and the limit is `J J* ζ`. The conjugate weight is a second use of `band` with `f̄`,
and `∫ f̄ = 1`. No sign of `B` is used, so the Hamiltonian without shift is right.

**`inverse_cells`** follows from `width`: `c_k / n_k ≥ n_k → ∞`.

## 3. Question 2: the hypotheses of `neutral-ring-heat.band` and the bound `c_k`

Both are met and checked in Lean (§5). `d^n ≤ N` is `card_le`; `‖K_k‖ ≤ c_k < N_k` is `spin-tower-repad.norm` with `energy_lt`; `N_k ≥ n_k → ∞`;
the block `Y^{⊗m}` has its nested standard solution; and `c_k < N_k ≤ N_k^36 / 4` since `N_k ≥ 2`.

For `x` in the sparse space with `T* E₀* x = 0` one has `K E₀* x = c E₀* x`, so `⟨x, Qx⟩ = c ‖E₀* x‖² + N (‖x‖² - ‖E₀* x‖²) ≥ c ‖x‖²`. The bound
fails on the full data space, where `Q` is 0 off the sparse code. The proposal rightly takes `𝒳` to be the sparse space.

## 4. Questions 3 and 4: the source, and the size of the modules

- The account of the source is fair, apart from findings 1 and 3. (6) of L57 is not proved, and the proposal says that it replaces that step.
  The weight is more general than in the source, which takes `f ≥ 0` on `[-1, 1]`. For the actual rings `inverse_cells` is the claim of
  §4 with `ε_k = 1/n_k`, for `f` and `f̄`.
- `short-time-band` is one sitting. The parts exist: `norm_exp_comp_sub_comp_exp_le` (Duhamel with an intertwiner),
  `norm_cfc_comp_complement_le`, `tendsto_integral_mul_exp_cocompact`, `integral_inv_mul_comp_div_mul_exp`, `partial_isometry_support`,
  `continuous_stripUnitary_apply`. One lemma is new: the average of `e^{itB}` is `F(ηB)` for self-adjoint `B`. The version in
  `ConcreteTimeResolution.lean` is private and asks for `B ≥ 0`. The eigenbasis argument there carries over.
- `lattice-time-width` is one sitting. The work is transport: `Q` compressed to the subtype `𝒳`, its intertwining from `sparse-program.energy` and
  `exp_K_comp_T`, and `W` followed by the unitary regrouping. No step needs a new idea.
- Inputs to declare besides those named: `sparse-program.energy`, `spin-tower-repad.norm`, `nested-block-bend` (the standard solution of the
  block) and `output-words.continuity`.

## 5. What was checked, and how

- `TW.lean` elaborates; the only `sorry` are `band` and `width`. The copies of `TW`, `LimA` and `LV` on the draft branch are identical.
- `scratch/clock/review-tw/HypA.lean`: for every tower with `n_0 ≥ 2` and every schedule, late stages satisfy all hypotheses of
  `neutral-ring-heat.band`, with the energy off the band at least `c_k`. `HypB.lean`: the lower bound `c_k` of §3. Both are proved with the
  three standard axioms only.
- `scratch/clock/review-tw/band.py`: 1500 random cases with a complex discontinuous `f`, dimensions 1 to 15, codes of rank 0 and up,
  net energies not bounded by `g`, and `ε` from 1e-4 to 0.5. The error never exceeded 0.50 of the bound in §2.
- Read, not re-proved: the verified inputs, `IsVacuumScalingLimit`, `LatticeVacuumModel` and the outputs of `lattice-vacuum-limit`.
