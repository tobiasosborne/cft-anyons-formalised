# Review 1 of vacuum-pairing
Reviewer: Claude Opus 5.6. Prover: not recorded in `module.toml`. 2026-12-23.
Verdict: ACCEPT

No blocker, no major, no minor. The statement is true as written and the proof is complete, given its inputs.
`squeezed-heat` is still `draft`. Only its interface was read here, so the verdict rests on that output as stated.

## Findings
1. **nit**, <1>5 <2>1, simplification: the step is not needed. By <1>4, $gkP=J\subseteq I=gP$, so $kP\subseteq P$ at once
   by monotonicity of the action (`mobius_smul_mono g⁻¹`; compiled). Only `mobius-generators.dilate` is then used in <1>5, and
   the inputs `translate_le` and `conj_translate_le` could leave the interface. The step is correct as it stands.
2. **nit**, <1>1: all of it is in `Defs/MobiusAction.lean` already (`mobiusDilate_zero`, `mobiusDilate_add`,
   `continuous_mobiusDilate`). The Lean prover should not redo the matrix argument.
3. **nit**, interface: `von-neumann-algebra` is a declared input that the Lamport proof never cites. It is used only
   through the Lean type. Harmless.
4. **nit**, remark: "Separability of $H$ is not needed" is right, but under the hypotheses $H$ is separable anyway, since the
   weight spaces are finite-dimensional and have dense span. The countability argument in <1>7 is still the shorter way,
   because it needs no further input.

## Checked
- **Arcs.** Re-derived with the library's action: both $\mathrm{Rot}(\pm\pi)$ are $x\mapsto-1/x$ for $x\ne0$, and
  $h(c,l)x=c+lx/(l+x)$ for $x>0$. The last formula compiles in Lean from `mobiusRot_matrix` and `mobiusTranslate_smul_coe`.
  Also compiled, for all $0<c<d$: $0<u<v$, $h(c_1,l_1)u=c$ and $h(c_1,l_1)v=d$. So $c_1,l_1,c_2=u,l_2=v-u$ are positive,
  $kP=(c,d)=g^{-1}J$, and the direction is right. $0<c$ and $d<\infty$ both come from the closure of $J$ lying in $I$.
  The product $k=h(c_1,l_1)h(c_2,l_2)$ is literally the `hk` of `squeezed-heat.main`.
- **Algebras.** $a_0\in A(P)$, $b_0\in A(P)'$, $a_t\in A(g_tP)\subseteq A(P)$. $A(P)$ and not $A(k P)$ is the right algebra
  for $a_0$, because $S(0)=U(k)$ carries it to $A(kP)$. Locality for disjoint arcs is not used, as the remark says.
- **$F$ and $G$.** The inner product is linear in the second slot, so $F$ and $\Phi$ are linear functionals of $S(z)\xi$, and
  $G(z)=\overline{\Phi(\bar z)}$ is holomorphic, not antiholomorphic. One constant $C$ bounds both on the closed strips.
  $F(t)=\langle\Omega,b_0a_t\Omega\rangle$ and $G(t)=\langle\Omega,a_tb_0\Omega\rangle$, so they agree on the real line.
  $F(0)=\langle\Omega,ba\Omega\rangle=\langle\Omega,ab\Omega\rangle$, the last by $J\subseteq I$. The hypotheses of
  `two-sided-strip.average` are met, and its constant is right for $F=G=1$ and for $F=G=e^{iz}$.
- **Use of `squeezed-heat.main`.** Only its five clauses are used, with continuity, positive energy and heat from the net and
  the hypothesis. No norm or trace property of $X_1X_2$ beyond the two sums is used.
- **Expansion and passage to $\mathbb N$.** $\langle\zeta,X_1X_2\xi\rangle=\sum_i\langle X_2^*e_i,\xi\rangle\langle\zeta,X_1e_i\rangle$
  has the slots right. Two summable families have countable supports, and extension by $0$ along an injection of the union
  into $\mathbb N$ changes no sum. This covers any index set, including a finite one.
- **$\chi_1,\chi_2$.** Continuous on $\mathbb R\times\mathbb N$, which is second countable, hence strongly measurable for any $H$.
  The square integrals are $\nu(\mathbb R)\sum\|y_n\|^2$ and $\nu(\mathbb R)\sum\|x_n\|^2$, with $\nu(\mathbb R)=1/2$. They and $\mu$ are
  fixed before $a$ and $b$ appear, and depend only on the net, the arcs and the choices of $g$, $S$, $X_1$, $X_2$, basis and $j$.
- **Sum and integral.** The pointwise products are $\mu$-integrable as inner products of two $L^2$ functions, so Fubini applies.
  $wf_1$ and $wf_2$ are integrable separately, which justifies splitting the integral in the last step.
- **Right side.** All four identities of <1>18 re-derived, with the conjugation in <2>5:
  $\overline{\langle q_n,a^*\Omega\rangle\langle b\Omega,p_n\rangle}=\langle\Omega,aq_n\rangle\langle p_n,b\Omega\rangle$, which is the integrand
  of $\langle\chi_2,(a\otimes b)\chi_1\rangle$.
- **Degenerate cases.** If $H$ has finite dimension, $U$ is trivial and $S=X_1X_2=1$. Each of the two terms is then
  $\frac12\langle\Omega,ab\Omega\rangle$, because $ab=ba$. Computed on $\mathbb C^3$ with the diagonal net, random complex
  $X_1$, $X_2=X_1^{-1}$, a random basis and random diagonal $a,b$: both sides agree to $10^{-14}$. Dimension one is the same.
  Dimension zero is excluded by $\|\Omega\|=1$. The diagonal net also shows that a unique vacuum is not needed.
- **Lean type.** It elaborates against the current `Defs` (with `sorry`). It says the same as the statement: $\mu,\chi_1,\chi_2$
  are quantified before $a$ and $b$, `a (b Ω)` is $ab\Omega$, `(A.algebras I).commutant` is the centralizer, `compLpL` is
  $a\otimes b$ pointwise almost everywhere, and `inner ℂ` is linear in the second slot. It does not say that $\mu$ is
  $\sigma$-finite, and neither does the statement. `split-from-trace-class` states its next input for an arbitrary measure.

## Orchestrator
Finding 1 entered on 2026-12-23: <1>5 shortened, inputs `translate_le` and `conj_translate_le` dropped. Finding 2 passed on to the Lean proof. 3 and 4 need no change.
