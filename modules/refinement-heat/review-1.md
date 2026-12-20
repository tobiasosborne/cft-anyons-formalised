# Review 1 of refinement-heat
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). 2026-12-20.
Verdict: ACCEPT

No blocker, no major, no minor, two nits. The three outputs are true as stated, in TeX and in the Lean types, and
every step follows from its justification.

## Findings

1. **nit**, statement of chain and interface notes: some hypotheses are stronger than needed. None of them costs the
   application anything, and no change is requested.
   - `hr0 : 0 < r` can be dropped in `chain`: for `r ≤ 0` one has `r ≤ 0 < ρ_k`, and the rest is unchanged. It is
     needed in `bound`.
   - `D_0 ≥ 0` can be weakened to `D_0 ≥ -1`, since `Z_0(t) ≤ d e^t` is enough. The notes say that `chain` "needs"
     `D_0 ≥ 0`.
   - `hD` follows from `hD0`, `hN` and `hstep`: the Loewner order contains the self-adjointness of the difference, so
     `D_{k+1}` is self-adjoint when `D_k` and `N_k` are. Keeping it matches `refinement_gap_chain`.
   - `0 ≤ n 0` can be dropped in `schedule`: the negative `n_k` form an initial segment and contribute negative terms.
2. **nit**, step ⟨1⟩12⟨2⟩2: the case distinction on `d` is not needed in Lean. `Real.le_exp_log` gives
   `d ≤ exp (log d)` for every real `d`, also for `d = 0`, and `Real.log_natCast_nonneg` gives `0 ≤ log d`.

## Checked

**chain, the statement.** Re-derived independently by the shorter induction given below.
- Directions: the input gives `Tr e^{-t a_k c_k N_k}` at step `k`, later steps shrink the time to `ρ t c_j`, and
  `r ≤ ρ_k` with `c_j N_j ≥ 0` makes the factor at `r s c_j` the larger one. The factor `e^s` is right: the exponents
  telescope to `t(1 - ρ_{k+1})`.
- Degenerate cases: `L = 0` and `k = 0` read `Z_0(s) ≤ e^s d`; `s = 0` reads `dim K_k ≤ d ∏ dim F_j`, true since the
  `U_j` are injective; `K_0 = 0` forces all `K_k = 0`.
- Hypotheses that are needed, with counterexamples (all spaces `ℂ`, `U_k = 1`, unless stated):
  - `D_0` bounded below: `D_0 = -2`, `L = 0`, `s = 1` gives `e² > e`.
  - `N_k ≥ 0`: `N = -1`, `c = 4`, `ε = 0`, `D_0 = 0`, `D_1 = -4`, `r = 1/2`, `s = 1` gives `e⁴ > e³`.
  - `c_k ≥ 0`: the same with `N = 1`, `c = -4`.
  - `s ≥ 0`: `D_0 = 1`, `L = 0`, `s = -1` gives `e > e^{-1}`.
  - `ε_k ≥ 0`: `ε = (1, -1/2)`, `r = 1`, `D_0 = 0`, `c_0 N_0 = 5`, `D_1 = 2`, `k = 1`, `s = 1` gives `e^{-2} > e^{-4}`.
  - `U_k` isometric: `U_0 = 0`, `dim K_1 = 10`, `D_1 = 0`, `N_0 = 0`, `s = 1` gives `10 > e`.

**schedule, the statement.** Re-derived. `m = 0` is `0 ≤ 1/((1-β)x)`; `m = 1` follows from `y e^{-xy} ≤ 1/(ex)`;
`n_0 = 0` is allowed and contributes `0`. The constant is the one of the source's integral comparison and is
approached as `β → 1`.

**bound, the statement.** Re-derived.
- The exponent is `C(A+1) · 1/((1-β) r s γ)`.
- `n_0 ≥ 1` enters twice: `M_k ≤ A n_k + 1 ≤ (A+1) n_k`, and `c_k > 0`. So the sign of the `c_k` need not be assumed.
- Some lower bound on `n_0` is necessary: `A = 0`, `C = 1`, `M_0 = 1`, `F_0 = ℂ²`, `N_0 = diag(0,1)`, `γ = 100`,
  `β = 0.1`, `r = 1`, `n_0 = 10⁻⁴`, `s = 0.1` gives about `2.00 > 1.24`.
- Second form: `e^s ≤ e^{1/s}` and `d ≤ e^{(log d)/s}` for `0 < s ≤ 1`. For `K_0 = 0` the left side is `0`, so
  Lean's `Real.log 0 = 0` does no harm.

**Numerical test** (`scratch/refinement-heat/review/test.py`). No violation in any of these:
- `chain`: 3000 random matrix chains with `L ≤ 3`, at five times each, with and without slack in the step
  inequality and in `r`.
- `schedule`: 200000 random schedules, about 30 % of them with `n_0 < 0`. Largest ratio to the bound `0.89`.
- `bound`: 20000 commuting chains with `L ≤ 11`, the step inequality an equality, and full binomial details.

**Against the source, PR95.1 at `p = 1`.** The module says what the heat assertion of PR95.1 needs.
- `⌈An⌉ ≤ An + 1` for the source's `A`. `number_operator_heat_trace_le` supplies `hζ` for all real `τ` from the
  multiplicity bound, including `l = 0`, where the source has one zero vector.
- `n k` is the larger size of step `k`, so `c_k = γ n_k` is the source's `γ n`, and `n_k ≤ β n_{k+1}` is
  its `m ≤ βn`. The sizes are positive integers, so `n_0 ≥ 1`. The convention is that of `refinement_product_bound`,
  whose conclusion has exactly the form of `hr`.
- `r ∏(1 + ε_k) ≤ 1` is the source's lower bound on the product of the `a_n`, at `p = 1`.
- `D_0 ≥ 0` holds on the base rings, by the zero and the gap `g > 0` on the whole joint space.
- The base sizes are finitely many, so `log dim K_0` has a maximum. `C′` is explicit and increasing in it.
- `schedule` gives the constant of the integral comparison on the disjoint intervals `[βn, n]`.
- The source's lower ratio `α n ≤ m` is not used by its proof either.

**The growth assumption.** `chain` and `bound` together meet the request of 2026-12-20.
- With `c = 1`, `ε = 0` and a fresh two-level detail at each step, `Z_L(s) = (1 + e^{-s})^L` grows with the depth
  (`6·10⁶` for `L = 50`, `s = 1`). `chain` allows this, because its right side contains the same product.
- `bound` gives uniformity only through `c_k = γ n_k` with geometrically growing `n_k`.
- The bound is uniform in the sense the source needs. For a family of chains one uses one `r`, one set
  `A, C, γ, β` and a common bound on `dim K_0`; the constant contains neither `L` nor `k`. The remark after the proof
  says this.

**What the lattice application needs.** Nothing is missing for the heat bound. PR95.4 proves the step inequality for
`p = 1` as well as `p = 11`, and PR95.5 states that the heat bound holds at `p = 1`. The errors in PR95.5 are only
summable along chains, with no power decay, and `bound` covers this because it takes `r` abstractly. The case `p > 1`
of PR95.1 itself is not covered, as the interface says.

**The proof.**
- ⟨1⟩2: partial products of factors at least `1` increase, hence `r ≤ ρ_k` for all `k ≤ L`.
- ⟨1⟩3: the claim is for all `t ≥ 0` at once and is used at `a_k t ≥ 0`. The input is applied at the time `t`, with
  its hypotheses met for `k + 1 ≤ L`. The detail factor moves down by `ρ_{k+1} ≤ a_k` and `t c_k ≥ 0`. All multiplied
  factors are nonnegative.
- ⟨1⟩5 and ⟨1⟩6: the scalar inequality is `w ≤ e^w - 1` at `w = x(1-β)y`, and the sum telescopes by
  `n_p ≤ β n_{p+1}`.
- ⟨1⟩8 to ⟨1⟩11: `(1+u)^M ≤ e^{Mu}` with `u = C e^{-τ} ≥ 0`, and `schedule` is applied with `m = k`, where
  `j + 1 < k ≤ L` supplies its hypothesis.

No step needs an idea that the proof does not give.

**Inputs.** All eight are used, each as its interface states it, and nothing else. The three Mathlib citations exist at
the stated lines with the stated content.

## For the Lean prover

- **A shorter induction for `chain`, without `ρ_k`.** Prove by induction on `k ≤ L`, for all `t ≥ 0` and all `q > 0`
  with `q * ∏ i ∈ range k, (1 + ε i) ≤ 1`, that `Z_k(t) ≤ e^t * d * ∏ j ∈ range k, ζ_j(q * t * c_j)`.
  - Base: `Z_0(t) ≤ d ≤ e^t d`.
  - Step: use the claim at `k` with the time `a_k t` and with `q (1 + ε_k)` in place of `q`. The exponents add to
    `t(1 - a_k) + a_k t = t`, the times agree since `q (1 + ε_k) a_k t = q t`, and `q ≤ a_k` follows from
    `q (1 + ε_k) ≤ q ∏_{i<k+1} (1 + ε_i) ≤ 1`.
  - At the end take `q = r`, with `r ∏_{i<k} ≤ r ∏_{i<L} ≤ 1`.
- `CftAnyons.one_le_prod_and_mul_prod_le` in `RefinementGap.lean` is exactly `1 ≤ ∏_{i<k}` and `r ∏_{i<k} ≤ 1` for
  `k ≤ L`. It is `private` and `refinement-gap` is not an input, so copy its few lines: `Finset.one_le_prod₀` and
  `Finset.prod_le_prod_of_subset_of_one_le₀` with `Finset.range_subset_range`.
- Nonnegativity of the traces: rewrite with `re_trace_exp_neg_smul_eq_sum_bottomEnergy`, then `Finset.sum_nonneg`.
- The input has the times as `s * (1 + ε)⁻¹` and `s * (1 + ε)⁻¹ * c`, the output as `r * s * c j`. State the two
  traces as local functions of a real time and rewrite the argument there.
- Products: `Finset.prod_range_succ`, `Finset.prod_nonneg`, `Finset.prod_le_prod₀`, `Real.exp_sum`.
- `bound`: `Real.add_one_le_exp`, `pow_le_pow_left₀`, `Real.exp_nat_mul`.
- `s ≤ 1`: `one_le_one_div`, `le_div_self`, `Real.le_exp_log`, `Real.log_natCast_nonneg`.
