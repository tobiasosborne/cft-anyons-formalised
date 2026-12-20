# Review 1 of vector-limit

Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). 2026-12-20.

Verdict: ACCEPT

The output is true as stated, in TeX and in the Lean type. Every step is correct and no step needs an idea that the
proof does not give. There is no blocker and no major.

## Findings

1. **minor**, interface (no step): the hypotheses restate an existing definition. `stage-tower` in
   `db/definitions/limits.toml`, in Lean `CftAnyons.StageTower` (`lean/CftAnyons/Defs/StageComparison.lean`), is exactly
   this data without `G` and `j`: comparison maps `Λ k`, isometries `V k`, increasing initial projections, and
   `summable_norm_sub` with the same operators as `hsum`. No module uses it yet, and the audit of 2026-12-17 already
   remarks on that. With `P k := (Λ k)† ∘L Λ k` the two sets of hypotheses are equivalent. If the output stays
   unbundled, the project has two forms of one notion and every user of a tower has to unpack it.
   Repair, for the orchestrator to decide before acceptance. Either state the output for `(T : StageTower K 𝓗)` with
   `j`, `hj` and `(T.Λ k)† ∘L T.Λ k` for `P k`, and add `stage-tower` as an input; step <1>1 is then the field
   `proj_comp_proj_of_le`. Or keep the statement and say in `notes` why it is unbundled, with a corollary for
   `StageTower`. The mathematics of the proof is the same in both cases.
2. **nit**, interface notes: the module does not output `‖Λ k‖ ≤ 1`, which `heat` and `heat_limit` of
   `vector-heat-limit` take as a hypothesis (`hΛ`). It follows in one line from `hP` and `hΛ` (step <1>2), and it is the
   field `norm_le_one` of a `StageTower`. Nothing is lost, but whoever combines the two modules needs it.
3. **nit**, preamble and <1>4: `R_k` is used as a number before <1>4<2>1 shows that the series converges. The preamble
   says so and nothing is circular. In Lean the question does not arise, as `∑'` is total.

## Checked

**The statement, independently of the proof.**

- *Numerical test* (`scratch/vector-limit/review/test.py`). 400 random towers of length 14 with `dim 𝓗` from 1 to 4,
  nested ranges of the `j_k`, stages and `P_k` that may be 0 at the start, `P_k = 1` at the end, and random `Λ_k` whose
  errors have several sizes. The rate held for all `m ≤ k`, including `m = k`, with no violation. The largest ratio of
  the two sides was 1, so the constant cannot be improved. By hand: on ℂ with `Λ_0 = 1` and `Λ_k = e^{iθ}` for `k ≥ 1`,
  both sides at `m = k = 0` are `|1 - e^{iθ}|`.
- *Degenerate cases.* `𝓗 = 0`: `J = 0`, both sides are 0. `G = 0` forces `K_k = 0`, then `P_k = 0`, and `hlim` forces
  `𝓗 = 0`. `K_k = 0` and `P_k = 0` for small `k` are allowed; the bound for `P_m = 0` is `0 ≤ R_k`. `P_k = 1` from some
  `k` on is the case in which the rate is a bound on all of `𝓗`.
- *Final projections.* `Λ_k Λ_k†` enters nowhere, so it need not be related to the range of `V_{k-1}`. The `j_k` need not
  be onto, and the union of their ranges need not be dense.
- *Index arithmetic.* The summand of `hsum` at `k + i` is
  `‖V (k+i) ∘ Λ (k+i) - Λ (k+i+1) ∘ P (k+i)‖`, which is the term of the series in the conclusion. `k + i + 1` is
  `(k + i) + 1` by parsing, so the types agree without a cast. For `m = k` the first increment uses `P_k P_k = P_k`.
- I read the Lean type but did not elaborate it.

**The hypotheses.** They are consistent, and none of the following can be dropped.

- `hP` is not redundant. `hΛ` gives only `P_k ≥ 0`. On ℂ take `P_0 = 1/2` and `P_k = 1` for `k ≥ 1`: all the other
  hypotheses hold. The strong limit and the isometry would survive without `hP`, but not the rate: for `P_0 = 4`,
  `Λ_0 = 2` and `Λ_k = 1` afterwards, the left side at `m = k = 0` is 4 and the right side is 2.
- `hmono` is needed for the rate. On ℂ² let `P_0` and `P_1` be the projections on two lines at angle `θ`, `P_k = 1` for
  `k ≥ 2`, `Λ_k = P_k`, and `V_k = j_k = 1`. At `m = 0`, `k = 1` the left side is `sin θ` and the right side is 0.
- `hlim`: with `Λ_k = P_k = 0` there is no isometry unless `𝓗 = 0`.
- `hsum`: `Λ_k = (-1)^k` on ℂ does not converge. `hj`: `j_k = (-1)^k`, `V_k = Λ_k = 1` does not converge, with all
  errors 0.
- Completeness of `K_k` and `𝓗` is used only for the adjoint, completeness of `G` for the limit.

**`J` not onto.** The example in the notes is right: `G = ℓ²`, `K_k = ℂ^k`, `𝓗` the closed span of the even coordinates;
all errors are 0 and `J` is the inclusion. An example with nonzero errors: `𝓗 = ℂ`, `K_k = G = ℂ²`, `V_k = j_k = 1`,
`P_k = 1`, `Λ_k z = z (cos 2^{-k}, sin 2^{-k})`. The errors are `2 sin(2^{-k}/4)`, which is summable, and `J z = (z, 0)`.

**The source** (d5f7a65, `research/net-vector-limit.md` §1 and the paragraph "Direct limit and isometry J" of its review).

- `P_{k+1} P_k = P_k` is `P_k ≤ P_{k+1}` for projections, so with `hlim` it is the right reading of `P_k ↑ 1`. The input
  in L40 (`research/net-finite-bins.md`) has increasing finite-rank cutoffs `P_k ↑ 1` and `T_k* T_k = P_k`, which agrees.
- `hsum` is the first half of (1) with the same operators, `V_{k+1,k} Λ_k - Λ_{k+1} P_k`, in operator norm.
- The conclusion is the source sentence (norm Cauchy on `P_m 𝓗`, strong convergence on `𝓗`, `J` isometric) with the rate
  made explicit. `‖j_k Λ_k P_m - J P_m‖ → 0`, which the review of L42 uses later, follows with `tendsto_sum_nat_add`.
- The abstract `G` loses nothing for §2. Formula (3) needs from this module only `J` and the strong limit. Formula (4)
  also needs the dense union of the ranges of the `j_k`, and `vector-heat-limit.represented` has that as its own
  hypothesis `hdense`. The existence of the direct limit is not claimed in either module.

**The steps.** I re-derived all 14.

- <1>1 and <1>2 are correct; <1>2 is also what bounds `‖P_m ξ‖` in <1>3.
- <1>3: the sign and the factor `P_m` are right. The hypothesis `m ≤ k` enters only through `P_k P_m = P_m`.
- <1>4: the induction uses <1>3 at `k + n`, where `m ≤ k + n` holds.
- <1>5: the order of the choices is right. `m` depends on `ξ` and `ε` only, then `N ≥ m` is chosen for `R_N`. The bound
  compares `A_l` with the fixed `A_N`, which is the form of `Metric.cauchySeq_iff'`.
- <1>6 and <1>7: linearity comes from uniqueness of limits, and the norm identity from `‖A_k ξ‖ = ‖P_k ξ‖`. Continuity of
  `J` is not assumed before it is known.
- <1>8 and the QED: the bound holds for every `ξ` with one constant `R_k ≥ 0`, so it passes to the operator norm.

**Inputs.** Both declared inputs, `isometry` and `projection`, are used as the database states them. No other module,
definition or truth is used. The Mathlib locators in the proof have the right names and line numbers.

## For the Lean prover

All of these exist in Mathlib v4.36.0 or in `lean/`. I did not compile a proof with them.

- `dist_le_tsum_of_dist_le_of_tendsto₀` (`Mathlib/Topology/Algebra/InfiniteSum/Real.lean:49`) replaces <1>4<2>2 and <1>8.
  Apply it to `f n = j (k+n) (Λ (k+n) (P m ξ))` and `d n = δ (k+n) * ‖ξ‖`, then use `tsum_mul_right`. The hypothesis on
  consecutive terms is <1>3.
- `cauchySeq_of_dist_le_of_summable` (same file, line 30) gives the Cauchy property of `A_k P_m ξ` directly. If you use it,
  <1>5 needs only an ε/3 argument with <1>2, and the tail `R_k → 0` is not needed.
- `summable_nat_add_iff`, `tendsto_sum_nat_add` and `tsum_nonneg` for the tails. The first two write the terms as
  `f (i + k)`, the statement has `k + i`; use `add_comm`, or `Summable.comp_injective` with `add_right_injective k`.
- `ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right` (`Mathlib/Analysis/InnerProductSpace/Adjoint.lean`) for
  <1>2, once for `Λ k` and once for `P k`. `IsStarProjection.norm_le` (`Mathlib/Analysis/CStarAlgebra/Basic.lean:294`)
  gives `‖P k‖ ≤ 1` without Cauchy–Schwarz.
- `cauchySeq_tendsto_of_complete` for the limit, `linearMapOfTendsto` with `tendsto_pi_nhds` for its linearity, and
  `tendsto_nhds_unique` for <1>7.
- `J` is the structure `{ toLinearMap := …, norm_map' := … }` of `LinearIsometry`. No bound is needed first.
- `ContinuousLinearMap.opNorm_le_bound` for the QED, and `LinearIsometry.norm_map` with `map_sub` for `j (k+1)` in <1>3.
- `Nat.le_induction` for <1>1. `CftAnyons.StageTower` has that step as a field, see finding 1.
