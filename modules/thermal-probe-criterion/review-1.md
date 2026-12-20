# Review 1 of thermal-probe-criterion
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). Date 2026-12-20.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, interface: the definition `strip-unitary` is declared as an input but `lamport.tex` never cites it. The symbol
   $\Ug{Q}{t}$ occurs in <1>1 to <1>3, so the input is right. Add `\dref{strip-unitary}` in <1>1, or leave it.
2. **nit**, interface, `notes`: the sentences "so along a nontrivial filter the limit function is continuous with value 0 at 0. This
   replaces ..." describe an earlier plan. The proof does not show that $\varphi$ is continuous. The later sentence about $i_0$
   is the correct one. Delete the earlier one.

## Checked

**The statement, before the proof.**

- *Trivial filter.* (a) with $\delta_0=1$, (b) with $q_0=1$ and (d) hold because every eventual statement holds. (c) also needs one bound
  for all $B_i$ and $b$, which is the hypothesis on $(B_i)$ together with $\norm{b}$, and total boundedness of one-point sets. So all
  four are true, for every $b$. The hypothesis of boundedness is needed here: the bound in (c) is over all $i$, not eventual.
- *Zero spaces.* If $\Hlim=0$, then $\Tr X_i\to0$. (c) and (d) are empty statements. The defect is at most $4M^2\Tr X_i\to0$, which gives
  (a). For fixed $r$ the band of $X_i$ above $r$ is eventually $0$, which gives (b). If $K_i=0$ eventually and the filter is nontrivial, then
  $X=0$, so $\Hlim=0$ by injectivity.
- *$M\le0$.* $M<0$ forces an empty index set, hence the trivial filter. $M=0$ gives $B_i=0$. For a nontrivial filter then $b=0$ and all four hold.
- *The swap of the source.* $K_k=\CC^2$, energies $0$ and $k$, $\Hlim=\CC$, $X=1$, $b=0$. The weak limit holds. The defect of $B_k$ plus that of its
  adjoint is $4(1+\ee^{-k})(1-\operatorname{sinc}(\delta k))\to4$ for each fixed $\delta$, so (a) fails. In (b) the norm is $1$
  as soon as $\ee^{-k}<q$. In (c) the output has norm $1$ and the limit is $0$. In (d) both squares have the vacuum entry $1$ and not $0$.
  All four fail together.
- *One direction only.* For $B_k=\lvert k\rangle\langle0\rvert$ one square, one half of (b), one half of (c) and one of the two defects fail, and the
  other halves hold. The same happens for the adjoint. So both halves in each condition are needed, and they fail together. I computed the
  defects of these three families numerically for $\delta=10^{-1},10^{-2},10^{-3}$ and $k=10,10^3,10^6$: the sum tends to $4$, $2$ and $2$.
- *Without the weak limit* the equivalence is false in both directions. On a constant heat limit on $\CC$ take $B_k=(-1)^k$, $b=1$: (a), (b) and
  (d) hold, (c) fails. For the swap with $b=1$ instead of $0$, (d) holds and (a), (b), (c) fail. The proof uses the hypothesis only in <1>11 and for
  (d) $\Rightarrow$ (c) in <1>12. The remark after the proof says this correctly.
- *The list.* The four members of the `TFAE` list are (a) to (d) of the TeX, in this order, with `Unit` for the one-point set and (d) as one
  conjunction. Boundedness is not part of the Lean predicates, and the hypothesis `hB` supplies it.

**Against the source** (`thermal-probes.md` §§1, 2 at `7ca309f`). Its $\lim_{\delta\downarrow0}\limsup_k(\ldots)=0$ is the quantifier order
$\forall\varepsilon\,\exists\delta_0\,\forall\delta<\delta_0$, eventually, $\le\varepsilon$, because the defects are nonnegative. The same holds for (4) with
$r=\ee^{-\beta R}$, $q=\ee^{-\beta M}$, and $\one-\band{X_i}{q}$ is $1_{(M,\infty)}$. (5) and the squares agree. With $X=\ee^{-\beta H}$ the time is
rescaled by $\beta$, which does not change the test. The one thing that is weaker is the single label, which the interface announces and gives to
`thermal-sectors`. More general here: an arbitrary filter instead of a sequence.

**The steps of (c) ⇒ (a).**

- <1>1 to <1>3: rederived. Only unitarity, the group law and strong continuity on $K$ enter, and $Q=X_i$ meets their hypotheses.
- <1>4: $\Tr(Q\adj VV)=\sum_k\ip{Qe_k}{\adj VVe_k}=\sum_k\ip{VQe_k}{Ve_k}$, with $\adj Q=Q$ from $0\le Q$. Confirmed numerically on random
  $4\times4$ examples, together with $h(0)=0$ and a vanishing imaginary part.
- <1>5: the integrand is $\RePart h$ with the same order of factors as `thermalDefect`. The half-open interval $(-\delta,\delta]$ is what Mathlib
  asks for, and the factor is $\frac1{2\delta}\cdot m\cdot2\delta$. In the text integrability is needed and given by <1>4. In Lean it is not needed. <1>4
  is still needed for <2>3 of <1>8.
- <1>6: compared with the Lean statements on the branch of `output-words`. `timeTranslate` with $\Theta=$ `Unit` and `T = 1` gives the parameter type
  `Unit × Set.Icc (-1) 1`. The maps $t\mapsto(\ast,t)$, the constant map and the diagonal are legitimate for `reindex`. `sub` gets the same parameter type
  twice, and `comp` with the adjoint family first gives $\adj{V(s)}V(t)$. $\Theta$ can be the subtype `Set.Icc (-1 : ℝ) 1` throughout.
- <1>7: `tendsto_trace` has the order $X_iW_i$, as $h$ has, and the estimate is for all $\theta$ at once. $\varphi$ does not depend on $\eta$. $\varphi$ is
  defined on $\Theta$ only, and <1>8 uses it only there.
- <1>8: $i_0$ depends on $\varepsilon$ and $\delta_0$ on $\varepsilon$ and $i_0$. Neither depends on $\delta$ or $i$. The eventual set does not even depend on
  $\delta$. Nontriviality is used once, for the existence of $i_0$. $\abs t<\delta_0\le1$ keeps $t$ in $\Theta$, and $\abs t\le\delta<\delta_0$ covers the
  endpoint $t=\delta$.
- <1>9: the adjoint family needs only `adjoint`, and $\thd{X_i}{\delta}{\adj{B_i}}$ is the defect of that family. The minimum of the two $\delta_0$ works.
- <1>10 to QED: (a) ⇔ (b) ⇒ (c) ⇒ (a) and (c) ⇔ (d). The inputs have exactly these hypotheses, for every filter.

**Inputs.** All module outputs and both truths are cited and used as stated. Nothing undeclared is used.

## For the Lean prover

I checked by reading that these exist. I compiled nothing.

- <1>2 to <1>4 in a few lines: `continuous_clm_apply` (`Mathlib/Analysis/Normed/Module/FiniteDimension.lean:534`) says that on a finite-dimensional space a map
  into operators is norm continuous if it is strongly continuous. With `continuous_stripUnitary_apply`, $t\mapsto\Ug{X_i}{t}$ is norm continuous. Then
  `Continuous.clm_comp`, subtraction and the continuity of `ContinuousLinearMap.adjoint` (a `LinearIsometryEquiv`) give the continuity of the operator in the
  trace, and `LinearMap.continuous_of_finiteDimensional`, for the linear map $T\mapsto\Tr T$ on `K →L[ℂ] K`, the rest. No basis and no
  moving of adjoints is needed. If you keep the sum: `stdOrthonormalBasis`, `LinearMap.trace_eq_sum_inner`, `Continuous.inner`, `continuous_finsetSum`.
- <1>1: the equation `stripUnitary X 0 = 1` is proved only inside other proofs (`StripGeneratorCalculus.lean:50`, `OutputWords.lean:97`). Copy those lines.
- <1>5: `intervalIntegral.norm_integral_le_of_norm_le_const`, `Set.uIoc_of_le`, `Complex.abs_re_le_norm`. `thermalDefect_le` in `ThermalEscapeTest.lean` is
  private and is a different bound.
- <1>6: `hV := ((hC.timeTranslate 1).reindex fun t ↦ ((), t)).sub (hC.reindex fun _ ↦ ())` and `hW := (hV.adjoint.comp hV).reindex fun t ↦ (t, t)`. All names are in
  `CftAnyons.HeatLimit.FullOutput` on the branch `t3/formalize-output-words`, so merge that branch first.
- <1>7: `exists_hilbertBasis`, then `P.tendsto_trace`. `X ∘L V† ∘L V` associates to the right, so its trace should be that of `thermalDefect` without rewriting.
- <1>8: `Filter.eq_or_neBot`, `Filter.eventually_bot`, `Filter.Eventually.exists`, `Metric.continuousAt_iff`, `abs_lt`.
- The equivalence: `tfae_have` and `tfae_finish` (`Mathlib/Tactic/TFAE.lean`), with `thermallyContinuous_iff_noEscape`, `fullOutput_of_noEscape` and
  `fullOutput_iff_squares`.
- The `CompleteSpace` instance on finite-dimensional spaces is a `local instance` in every file. Repeat it.
