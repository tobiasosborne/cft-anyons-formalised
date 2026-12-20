# Review 1 of thermal-sectors
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). Date 2026-12-20.
Verdict: ACCEPT

## Findings

No blocker, no major.

1. **minor**, interface and the remark "(Source)": the three outputs transfer conditions (a) and (b) of `thermal-probe-criterion` to the two labels,
   but not its hypotheses or its conditions (c) and (d). For that theorem on the sum one also needs the bound, the weak limit (3), the output
   convergence (5) and the two squares in terms of matrix elements between the labels. Nothing false follows, but without this the
   reduction that the notes of `thermal-probe-criterion` announce is not complete in the library. Add a fourth output, here or in a short module
   that imports both:

   > **transfer.** Let $P,P'$ be heat limits along $l$ and $Q$ a heat limit on the sums with the values on pairs given in `sum`. Let
   > $B_i\colon K_i\to K_i'$ and $b\colon\Hlim\to\Hlim'$ be bounded, $\tilde B_i(x,y)=(0,B_ix)$ and $\tilde b(x,y)=(0,bx)$. Then
   > (i) $\norm{\tilde B_i}=\norm{B_i}$;
   > (ii) $(\tilde B_i)$ has the weak limit $\tilde b$ on $Q$ if and only if $\ip{J'\eta}{j_i'B_i\adj{j_i}J\xi}\to\ip{\eta}{b\xi}$ for all $\xi\in\Hlim$, $\eta\in\Hlim'$;
   > (iii) $(\tilde B_i)$ converges to $\tilde b$ in full output on $Q$ (one-point parameter set) if and only if $\sup_i\norm{B_i}<\infty$,
   > $\norm{j_i'B_i\adj{j_i}J\xi-J'b\xi}\to0$ for all $\xi\in\Hlim$ and $\norm{j_i\adj{B_i}\adj{j_i'}J'\eta-J\adj{b}\eta}\to0$ for all $\eta\in\Hlim'$;
   > (iv) $\adj{\tilde B_i}\tilde B_i$ has the weak limit $\adj{\tilde b}\tilde b$ on $Q$ if and only if $\ip{J\eta}{j_i\adj{B_i}B_i\adj{j_i}J\xi}\to\ip{\eta}{\adj{b}b\xi}$ for all $\xi,\eta\in\Hlim$,
   > and $\tilde B_i\adj{\tilde B_i}$ has the weak limit $\tilde b\adj{\tilde b}$ if and only if $\ip{J'\eta}{j_i'B_i\adj{B_i}\adj{j_i'}J'\xi}\to\ip{\eta}{b\adj{b}\xi}$ for all $\xi,\eta\in\Hlim'$.

   Proof: evaluate on pairs with <1>2, <1>3 and <1>4. The components in the other summand are $0$ on both sides. In (iii) the boundedness of the one
   operator $\tilde b$ and the total boundedness of one-point sets are automatic, and $\sup_i$ means one bound for every $i$, as in `FullOutput`.
   New inputs: the definitions `probe-family` and `full-output-convergence`.
2. **nit**, statement of `bands` and `defect`: the database defines $\band{X}{r}$ for $0<r\le1$ and $\thd{X}{\delta}{B}$ for $\delta>0$. The statement uses all real values
   and says only $\frac10=0$. Add in `bands` "with $\band{X}{r}$ the value at $X$ of the indicator of $[r,\infty)$", and in `defect`
   "with the oriented integral for $\delta<0$". Steps <1>15 and <1>16 already say it, and the Lean types are unambiguous.
3. **nit**, <1>11: "[0,1] contains the spectra of $X$, $X'$ and $D$" is used without a reason. It is not needed: the Lean type of
   `strip-generator-calculus.basic` has literally the function $z\mapsto z\,\ee^{-\ii t\log\abs z}$ of \dref{strip-unitary} on $\CC$. Delete the sentence, or
   cite $0\le Q\le\one$.
4. **nit**, the remark: the five Mathlib facts are external results without an entry in `db/truths/`. Each is a textbook fact with an exact locator and
   no hidden hypothesis (see below), so nothing depends on this. The orchestrator decides whether the remark is enough. <1>10 also uses that the preimage of a
   finite set under the injective map $\RR\to\CC$ is finite (`Set.Finite.preimage`), which the list leaves out.

## Checked

**The outputs, before the proof.**

- *1×1 blocks.* $K=K'=\CC$, $X=x$, $X'=y$, $B=1$ give $C_t=\ee^{\ii t\log(x/y)}-1$ and $\abs{C_t}^2=2-2\cos(t\log(x/y))$. So the two defects are
  $2x(1-\operatorname{sinc}(\delta\log(x/y)))$ and $2y(1-\operatorname{sinc}(\delta\log(x/y)))$. With $E=-\log x$ and $E'=-\log y$ the first is the formula of §2 of the
  source, with the input heat. The second has the output heat.
- *Numerically* (`scratch/thermal-sectors/review/check.py`): blocks of sizes (1,1), (2,2), (2,3), (3,1), 20 random complex cases each, a quarter of them with degenerate and shared
  eigenvalues, $\delta\in\{0.7,3,-1.3,0\}$ and $q,r\in\{-1,0,0.3,0.5,1,1.5\}$, with eigenvalues equal to the thresholds. Both identities of `defect` and
  both of `bands` hold with error at most $10^{-14}$. The two right sides of `defect` differ from each other by up to $20$, so the test sees a swap of the heats.
- *`sum`.* Every field of `HeatLimit` is proved: the three conditions on the heats and on the limit heat (<1>6), the isometries (<1>7), the finite trace norm (<2>2) and the convergence (<2>3, <2>4). The
  convergence is a squeeze in $[0,\infty]$ between $0$ and a sum of two functions with limit $0$. It holds for every filter, for $l=\bot$ trivially. The values on
  pairs determine the four data of $Q$, and the other fields are propositions, so the existence statement loses nothing.
- *Zero spaces.* <1>1 and <1>8 claim only norm at most $1$ for inclusions and projections, which is right for $0$. <1>4 holds since both
  bounds do. In <1>10 a zero space has empty spectrum, and both sides are the only operator on it.
- *`defect` for $\delta\le0$.* `thermalDefect` is $(2\delta)^{-1}$ times the interval integral. Both sides are this expression with equal integrands, so $\delta<0$, $\delta=0$ and integrability
  play no role. The real part is applied to equal complex numbers.
- *`bands` for other thresholds.* For $r\le0$ the band is $\one$ and for $r>1$ it is $0$, for $X$, $X'$ and $D$ alike. A threshold equal to an eigenvalue makes no difference,
  because the spectrum is finite.

**Against the source** (§1 at `7ca309f`, unchanged since). Each label has its own $\mathcal G_s$, so the sum $G\oplus G'$ is the right comparison space. One index $k$ for all
labels is one filter $l$. With $X=\ee^{-\beta H_s}$, $X'=\ee^{-\beta H_r}$ and $t$ for $\beta t$, $\Ug{X'}{t}B\,\Ug{X}{-t}$ is $A_k(t)$, the first defect is $\Delta_{k,\beta}(A;\delta)$ and the
second is $\Delta_{k,\beta}(A^*;\delta)$ with the output sector's heat, as the source says after (2). With $q=\ee^{-M}$ and $r=\ee^{-R}$, `bands` gives the norms in (4) and their adjoint versions. So (2) and (4)
between two labels are (a) and (b) of `thermal-probe-criterion` for $\tilde B_i$ on $Q$. Finding 1 is what remains. A probe from a label to itself needs no sum.

**The steps.** I derived each again before reading its justification.

- <1>2, <1>3: domains, codomains and the order of the factors are right, also $\adj{(\tilde A)}=\widehat{\adj A}$ and $\tilde A\hat C=0\oplus AC$.
- <1>8: the triangle inequality and the ideal bound are used as their interfaces state them. $\norm{\iota}\,\xtnorm{S}\,\norm{\pi}\le\xtnorm{S}$ is monotonicity in $[0,\infty]$ and holds also for
  $\xtnorm{S}=\infty$. <2>2 uses it with two finite terms.
- <1>10: no idea is missing. `mathlib-cfc-calculus` has both cases needed, $F=\RR$ with $a$ self-adjoint (`energyBand`) and $F=\CC$ with $a$ normal (`stripUnitary`). It
  asks for continuity on $\sigma(a)$ only, so the indicator is covered, since the spectrum is finite. It gives the two facts used: the value depends on $f$ on $\sigma(a)$ only, and a polynomial has the value
  $p(a)$. One polynomial on the union of the three spectra avoids any relation between them.
- <1>11: $VD=g_t(D)$ and the uniqueness for $D$ are used as `basic` states them, and <1>6 gives its three hypotheses for $D$. <1>12 follows from the group law and unitarity.
- <1>13, <1>14: $\adj{C_t}=\Ug{X}{t}\adj B\,\Ug{X'}{-t}-\adj B$, $\adj{Y_t}Y_t=\adj{C_t}C_t\oplus0$ and $\adj{Z_t}Z_t=0\oplus C_t\adj{C_t}$. The heats are on the right terms.

**Inputs.** Every declared input is cited, and only as its interface states it. No other module or truth is used.
The hypotheses of the five Mathlib facts: `LinearMap.trace_comp_comm'` needs free finite modules; `Module.End.finite_spectrum` finite dimension over a field;
`ContinuousLinearMap.spectrum_eq` completeness; `spectrum.preimage_algebraMap` the scalar tower $\RR,\CC,\BH{E}$; `Lagrange.eval_interpolate_at_node` injective nodes, here the identity. All hold here, so none carries
a real hypothesis.

## For the Lean prover

Each name was looked up in the sources. I compiled nothing.

- `S ⊕ T`: `(WithLp.prodContinuousLinearEquiv 2 ℂ E' F').symm ∘L S.prodMap T ∘L WithLp.prodContinuousLinearEquiv 2 ℂ E F` (`ContinuousLinearMap.prodMap`), private to the file. The projections are `WithLp.fstL` and `WithLp.sndL`.
- Norms and inner products: `WithLp.prod_norm_sq_eq_of_L2`, `WithLp.prod_inner_apply`, `WithLp.norm_toLp_fst`, `WithLp.norm_toLp_snd`, `WithLp.norm_fst_le`, `WithLp.norm_snd_le`.
- Adjoints (<1>2): `ContinuousLinearMap.eq_adjoint_iff`. Positivity (<1>6): `ContinuousLinearMap.nonneg_iff_isPositive` with `ContinuousLinearMap.isPositive_def'`.
- Trace (<1>5): `LinearMap.trace_prodMap'` with `LinearMap.trace_conj'` for `WithLp.linearEquiv 2 ℂ (K × K')`, in place of the cyclic trace.
- Instances: `WithLp.instProdCompleteSpace` and `WithLp.instModuleFinite`. `FiniteDimensional.completeSpace` is not a global instance, so repeat the `local instance` of `Defs/HeatLimit.lean`. If
  `FiniteDimensional ℂ (WithLp 2 (E × F))` is not found, `ForMathlib/ContractiveFactorization.lean:57` builds it by hand.
- <1>10: `ContinuousLinearMap.finite_spectrum` in `ForMathlib/CfcFiniteSpectrum.lean` (complex spectrum), then `cfc_congr` and `cfc_polynomial` with `Lagrange.interpolate` on the union. `cfc_eq_aeval_of_finite_spectrum`
  gives a polynomial for one spectrum only, so copy its proof instead of applying it three times. It is shorter to prove one lemma: if `D ∘L V = V ∘L S`, then `cfc f D ∘L V = V ∘L cfc f S`, by induction on the polynomial, and to
  use it for the two inclusions. For the real calculus, `cfc_real_eq_complex` reduces `energyBand` to the complex case.
- <1>10 on eigenvectors instead: `ContinuousLinearMap.cfc_apply_of_apply_eq_smul` and its real version `ContinuousLinearMap.cfc_real_apply_of_apply_eq_smul`. `Results/Limits/ThermalEscapeTest.lean:61` uses the latter for `energyBand`.
- <1>11: `stripUnitary_comp` with `exists_stripUnitary` gives the equation, and `stripGenerator_isSelfAdjoint` the uniqueness.
- <1>12 is proved as `adjoint_stripUnitary` in `Results/Limits/OutputWords.lean:92`. It is private, and `output-words` is not an input, so copy the ten lines.
- <1>8 and <2>4: `extendedTraceNorm_isNorm`, `extendedTraceNorm_comp_comp_le`, and `tendsto_of_tendsto_of_tendsto_of_le_of_le`.
- <1>15: rewrite the integrand with `funext` before unfolding anything else. No measurability is needed.
