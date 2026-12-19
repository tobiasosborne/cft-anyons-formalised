# Review 1 of thermal-escape-test
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). 2026-12-19.
Verdict: ACCEPT

No blocker, no major, no minor, 2 nits.

## Findings
1. **nit**, inputs, steps <1>5 <2>2 and <1>18 <2>1: the proof uses two definitions that the interface does not list. Step <1>5
   uses "the definition of the translate", which is `time-translate`. Step <1>18 <2>1 and the statement use that the limit heat
   has finite extended trace norm, which is part of `heat-limit`. Both are reached through the listed definitions, so nothing is
   missing in substance. Repair: add `heat-limit` and `time-translate` as definition inputs and cite them in these steps, as
   `heat-bands` does for `heat-limit`.
2. **nit**, statement and first line of `prose.tex`: both state again what $\sinc$ is, although the notation database has `sinc`
   with the same value at $0$. Harmless and consistent. The repetition can go.

## Checked
**`formula`.** True as stated. With $\Ug{X}{t}b_a=\ee^{-\ii t\log x_a}b_a$ the matrix element of the translate carries
$\ee^{\ii t(\log x_a-\log x_c)}$, so the argument of `Real.sinc` in the type has the right sign, and $\sinc$ is even in any case.
The first index of the double sum is the input, which carries the weight $x_a$, as in the source. The proof never uses that
eigenvalues are distinct or that the basis is a particular one. $\log x_a$ is never a junk value, since the hypotheses force
$0<x_a\le1$. `hδ` excludes $\delta=0$. The integrand is a finite sum of continuous functions, so the interval integral is not
a junk value.

**`low_band`.** True as stated. The type has no hypothesis `0 < r`. It follows from `hq` and `h`, so type and TeX
statement agree. The thresholds may be eigenvalues: the matrix entry survives exactly for $x_a\ge r$ and $x_c<q$, and then
$\delta\omega_{ac}\ge2$, also if $x_a=r$ or $r=1$. `-2 / δ` parses as intended. In finite dimension the spectrum is finite, so the
indicator in `energyBand` is always continuous on it and the junk value $0$ of `cfc` does not occur. The case $q=r$ is excluded by
$\ee^{-2/\delta}<1$.

**`equivalence`.** True as stated, with the quantifiers of `ThermallyContinuous` and `NoEscape`. For $l=\bot$ both sides hold
trivially. For $K_i=0$ all norms and defects are $0$. For $M=0$ all $B_i$ vanish, and a negative $M$ forces an empty index set, which
the proof covers by taking $\max(M,0)$. The choice of $\delta$ before $i$ in <1>17 and of $r$, then $q$, then $\delta_0$ in
<1>18 is the order the definitions need.

**Elaboration.** I read the three types against the Lean definitions and did not compile them. I see nothing that fails once the
binders are spelled out. `κ` needs `Fintype`. `energyBand` needs `CompleteSpace K`, which is not an instance for a
finite-dimensional space. The definition files provide it by a `local instance`, so the result file must repeat that line.

**Against the source.** With $x=\ee^{-\beta E}$, $r=\ee^{-\beta R}$, $q=\ee^{-\beta M}$ and time in units of $\beta$, the condition
$q\le r\ee^{-2/\delta}$ is $M\ge R+2/\delta$ in the source, and $x<q$ is $E>M$, so strict and weak inequalities match too.
`NoEscape` is (4) with `limsup` and limit written out, and `ThermallyContinuous` is (2), both with the adjoint.
`thermal-probe-criterion` uses only `equivalence`, with the same hypotheses. `output-from-bands` uses the definition `NoEscape` and
nothing from here. `growing-gap-swap` uses `formula`, which gives its limit $2$. Nothing they need is missing or weaker.

**Steps.** I re-derived every step and its constants. No step needs an idea that is not given.
- <1>2 to <1>4: the calculus on an eigenvector by interpolation is right over $\RR$ and over $\CC$. <1>4 uses `basic` as it is
  stated, with the complex symbol evaluated at $z=x_a$, where $\abs{z}=x_a$.
- <1>8 and <1>10: the mean is $2(1-\sinc(\delta\omega))$, and the three bounds hold with the stated constants, (c) for all real $y$.
- <1>12: the bound of the operator norm by the sum of squares is the usual Cauchy--Schwarz argument.
- <1>15 and <1>16, the departure from the source: for $x_a\ge r$ the $c$ with $x_c<q$ contribute at most
  $4\sum_c\abs{\ip{b_c}{Sb_a}}^2=4\norm{Sb_a}^2\le4\norm{S}^2$ for each $a$, and the weights $x_a$ then sum to at most $\Tr X$. This is
  correct. It replaces the rank of the band by $\Tr X_i$, which `consequences` bounds, so no regular threshold is needed.
- <1>18: the three parts are at most $\varepsilon/6$ each with the stated $\varepsilon_1$, $\varepsilon_2$ and $\delta_0$, for $B_i$
  and for $\adj{B_i}$. $A_1\cap A_2\cap A_3$ does not depend on $\delta$, which is more than the definition asks.

**Numbers.** `scratch/thermal-escape-test/review/num.py`, 400 random cases of dimension 1 to 5 with repeated eigenvalues and the
eigenvalue $1$. The defect by quadrature from its definition agrees with `formula` up to $2\cdot10^{-12}$. `low_band` and the bound of
<1>16 were never violated, with thresholds at eigenvalues. `low_band` had a nonzero left side in 175 tests.

**Inputs.** Every declared input is used, each as its interface states it: `tail` only in <1>18 <2>2, `consequences` only in
<1>18 <2>1, and of `basic` only the equation $\Ug{X}{t}X=g_t(X)$.

## For the Lean prover
All of these exist in the sources named.
- <1>2 to <1>4: `ContinuousLinearMap.cfc_apply_of_apply_eq_smul` (`ForMathlib/CfcFiniteSpectrum.lean`) and
  `ContinuousLinearMap.cfc_real_apply_of_apply_eq_smul` (`ForMathlib/OperatorTraceEigenbasis.lean`) replace <1>2. For <1>4,
  `stripUnitary_comp` with `exists_stripUnitary` (`Defs/StripUnitary.lean`) gives the equation directly.
- <1>6 and <1>7: `LinearMap.re_trace_mul_of_eigenbasis` (`ForMathlib/TracePositivePart.lean`) is the weighted trace, for
  `A * B` with `A = X`. `OrthonormalBasis.sum_sq_norm_inner_right` is Parseval.
- <1>8: `Complex.norm_exp_I_mul_ofReal_sub_one`, `integral_cos`, `intervalIntegral.integral_comp_mul_right`,
  `integral_exp_mul_I_eq_sinc`. For the sum in <1>9, `intervalIntegral.integral_finsetSum` and
  `intervalIntegral.integral_const_mul`.
- <1>10: `Real.sinc_le_one`, `Real.neg_one_le_sinc`, `Real.sinc_le_inv_abs`, `Real.sinc_neg`. For (c), `Real.sin_ge_sub_cube` has the
  constant $1/6$ for all $x\ge0$, so no integration is needed.
- <1>12: `ContinuousLinearMap.opNorm_le_bound`, `OrthonormalBasis.sum_repr'`, `Finset.sum_mul_sq_le_sq_mul_sq`.
- <1>18 <2>1: `Filter.Tendsto.eventually_le_const` bounds the trace by $\tau_0+1$ eventually.
- $\norm{\adj{B}}=\norm{B}$: `ContinuousLinearMap.adjoint` is a `≃ₗᵢ⋆`, so `LinearIsometryEquiv.norm_map` applies.
- `equivalence` imports the Lean results of `heat-bands` and `heat-functions`, which are not on `main` yet. `formula` and
  `low_band` do not depend on them and can be done first.
