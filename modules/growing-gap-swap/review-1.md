# Review 1 of growing-gap-swap
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). Date 2026-12-20.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, interface, `type`: the TeX statement (b) says that the constant family is bounded. `HasWeakLimit` does not include
   boundedness, and the type has no conjunct for it. Nothing is lost, since a constant family is bounded by $\norm{B}$.
   Either leave it or say so in the docstring.
2. **nit**, interface, `notes`: "β is absorbed into the units" hides a small shift. For general $\beta$ the source's example has
   $X_k=\operatorname{diag}(1,\ee^{-\beta k})$, so in the time $\beta t$ its gap is $\beta k$, not $k$. The module is the source's example at
   $\beta=1$. The source asks for one $\beta>0$ only, so this is enough for an existence statement. Say "the case $\beta=1$".
3. **nit**, <1>1: the two inequalities are in the Loewner order. The step proves what that definition asks (self-adjoint, nonnegative
   form), but does not cite \dref{loewner-order}, which enters only through `heat-limit`. No change is needed for Lean.

## Checked

**The statement, computed before reading the proof.**

- (a) At every $k\ge0$ the eigenvalues $1,\ee^{-k}$ lie in $(0,1]$, so all fields on `heat` hold. At $k=0$ the heat is $\one$, which is
  injective with $0\le\one\le\one$. `limitHeat` is $\one$ on $\CC$, with extended trace norm $1$. The difference of the embedded heats is
  $\operatorname{diag}(0,\ee^{-k})$, with trace norm $\ee^{-k}$ (at $k=0$ it is $1$). It tends to $0$ in `ℝ≥0∞`.
- (b) $\ip{J\eta}{BJ\xi}=\conj{\eta}\xi\ip{e_0}{e_1}=0$ for every $k$, in the order of arguments of `HasWeakLimit`.
- (c) The symbol in `stripUnitary` is $z\,\ee^{-\ii t\log\abs{z}}$. At $\ee^{-k}$ it gives $\ee^{-k}\ee^{\ii kt}$, so $U_t=\operatorname{diag}(1,\ee^{\ii kt})$.
  With `timeTranslate X t B = U_t B U_{-t}`: $B_se_0=\ee^{\ii ks}e_1$ and $B_te_1=\ee^{-\ii kt}e_0$, so the element is $\ee^{\ii k(s-t)}$.
  The inner product is linear in the second slot, so there is no conjugation.
- (d) With $p=(t,s)$, `p.2 - p.1` is $s-t$, which agrees with (c). The functional is $w_k(t,s)=k(t-s)/2\pi$.
- (e) From the Lean definition directly: $\Tr(X_k\adj{D}D)=(1+\ee^{-k})\abs{\ee^{\ii kt}-1}^2$ for $D=B_t-B$, and the mean over
  $[-\delta,\delta]$ with the factor $(2\delta)^{-1}$ is $2(1+\ee^{-k})(1-\sinc(\delta k))$. It is $0$ at $k=0$ and tends to $2$ for each fixed $\delta>0$.
- (f) The definition has the sum of the defects of $B$ and $\adj{B}$, $\delta$ chosen before the index, and "eventually along $l$". The
  sum tends to $4$ for every $\delta>0$, so $\varepsilon=1$ fails for every $\delta_0$. `atTop` on ℕ is nontrivial, as the negation needs.

A numerical check (`scratch/growing-gap-swap/review/check.py`) solves $UX=g_t(X)$ and integrates the definition of the defect. For $k=0,\dots,8$
and random $s,t$ it agrees with (c) and with $U_t=\ee^{\ii tH_k}$ to $10^{-13}$. For $k\in\{0,1,3,8\}$ and $\delta\in\{0.05,0.7,2.5\}$ it agrees with the
formula in (e) to $10^{-13}$. The trace norms in (a) agree, and the integral (d) for one Gaussian decays.

**Against the source** (`thermal-probes.md` §3 at `7ca309f`, unchanged since). The warning asserts five things: the physical compression is zero,
the matrix element is $\ee^{\ii k(s-t)}$, the distribution tends to zero, the diagonal is one, and the probe fails (2). All five are in the statement,
with the same $H_k$, swap and sign. The test (2) with $\lim_\delta\limsup_k=0$ is equivalent to `ThermallyContinuous`, because the defects are
nonnegative. The statement says more in two places. The limit $2$ in (e) is not in the source, and it is true. The class $L^1(\RR^2)$ in (d) is the one
§3 uses just before the warning. The compression is zero for every $k$, and the output records only the limit, which is what hypothesis (3) of the source needs.

**Steps followed closely.**

- <1>8: the truth is used as stated (complex case, normal operator, dependence on the spectrum only, value of a polynomial). Containment of the
  spectrum in $\{x_{k,0},x_{k,1}\}$ is enough. At $k=0$ the interpolation is the constant $f(1)$, so no division by zero occurs.
- <1>9: uniqueness of $U$ is not needed. The equation $\Ug{X_k}{t}X_k=g_t(X_k)$ on an eigenvector with nonzero eigenvalue fixes $\Ug{X_k}{t}e_a$.
  The extension of $g_t$ to $\CC$ is the one in the type of `basic`.
- <1>12 and <1>13: the truth is the version for a general finite-dimensional real topological vector space, in the section `NoInnerProduct` of the
  Mathlib file. So $\RR\times\RR$ with the sup norm fits and no inner product is needed. It has no integrability hypothesis. The character gives
  $\ee^{-2\pi\ii w(v)}$, so the factor $1/2\pi$ and the sign are right. $\norm{w_k}\ge k/2\pi$ with bounded compact sets gives convergence to the
  cocompact filter.
- <1>14: the output `formula` has $\log x_a-\log x_c=E_c-E_a$, with $a$ the input index and weight $x_a$. The terms $(a,c)=(0,1),(1,0)$ have
  weights $1,\ee^{-k}$ and arguments $\delta k,-\delta k$. Its hypotheses are <1>1, the standard basis and $\delta>0$. Equal eigenvalues at $k=0$ are allowed.
- <1>15 to <1>18: correct. <1>18 takes $\delta=\delta_0/2$ before the index, as the definition requires.

**Inputs.** Every declared input is used, and each module output only as its interface states it. `thermal-defect` is cited only in the remark, but its
symbol is in (e). `finite_rank` is used in <1>2 and <1>4. Nothing undeclared is used. `scripts/db.py check` passes.

## For the Lean prover

I read each of these in the sources but did not compile anything.

- **Eigenvector form of the calculus.** `ContinuousLinearMap.cfc_apply_of_apply_eq_smul` (`ForMathlib/CfcFiniteSpectrum.lean`) is <1>8. It replaces
  the whole step, including the case $k=0$.
- **Strip unitary.** `stripUnitary_comp` with `exists_stripUnitary` (`Defs/StripUnitary.lean`) gives the equation of <1>9. The private theorem
  `stripUnitary_apply` in `Results/Limits/ThermalEscapeTest.lean` is <1>9 for any eigenbasis. Copy its seven lines.
- **Diagonal operators on `EuclideanSpace ℂ (Fin 2)`.** `Matrix.toEuclideanCLM` with `Matrix.ofLp_toEuclideanCLM` and `Matrix.mulVec_diagonal`. The
  private theorems `diagonal_apply` and `diagonal_nonneg` in `Results/Limits/AnnulusCounterexamples.lean` are the pattern. The second goes through
  `Matrix.isPositive_toEuclideanLin_iff` and `Matrix.posSemidef_diagonal_iff`, and also gives $\one-X_k\ge0$. `toEuclideanCLM` is a star algebra
  equivalence, so $\adj{B}=B$ follows from `map_star` and a 2×2 matrix identity.
- **The embedding $J$.** `LinearMap.toSpanSingleton_homothety` gives the isometry. `ContinuousLinearMap.adjoint_toSpanSingleton` gives $\adj{J}=\ip{e_0}{\cdot}$.
- **Trace norm.** `extendedTraceNorm_le_finrank_mul` with `finrank_span_le_card` (or `finrank_span_singleton`) for <1>4. `HeatLimit.exists_const` in
  `Defs/HeatLimit.lean` shows the finiteness field for a finite-dimensional limit. Convergence: `Real.tendsto_exp_neg_atTop_nhds_zero`,
  `tendsto_natCast_atTop_atTop` and `ENNReal.tendsto_ofReal`.
- **Cocompact filter on the dual.** `tendsto_norm_atTop_iff_cobounded` and then `Metric.cobounded_le_cocompact`, which holds without properness of the
  dual. The lower bound is `ContinuousLinearMap.unit_le_opNorm` at $(1,0)$.
- **Riemann–Lebesgue.** `tendsto_integral_exp_smul_cocompact g volume`, then `Real.fourierChar_apply` and `Circle.smul_def`. The Haar instance on
  `ℝ × ℝ` is the additive form of `MeasureTheory.Measure.prod.instIsHaarMeasure`. If it is not found for `volume`, rewrite with
  `MeasureTheory.Measure.volume_eq_prod`. `Integrable g` is not needed for the proof.
- **Sinc.** `Real.sinc_neg`, `Real.sinc_zero`, `Real.sinc_of_ne_zero`, `Real.abs_sin_le_one`. `Real.sinc_le_inv_abs` bounds only from above, so <1>15 still
  needs the squeeze with $\abs{\sin}\le1$.
- **Defect.** `thermalDefect_eq_sum` with `EuclideanSpace.basisFun (Fin 2) ℂ`, `x = ![1, Real.exp (-k)]` and `Fin.sum_univ_two`.
