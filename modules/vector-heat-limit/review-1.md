# Review 1 of vector-heat-limit
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). 2026-12-20.
Verdict: ACCEPT

All four outputs are true exactly as stated, in the TeX and in the Lean form. Every step is correct, and none needs an idea that
the proof does not give. The one minor concerns a sentence of the interface notes, not a statement or a step.

## Findings

1. **minor**, interface notes on `heat_limit` (no step): the notes say that the finite heats are positive contractions "after the
   energies are measured above the actual ground energy". That is a shift by $E_k=\min\operatorname{spec}\mathsf H_k$, which depends
   on $k$. Hypothesis (1) is stated for the unshifted $\mathsf H_k$, so this route also needs $E_k\to0$, which nothing here supplies.
   The source of L60 (`thermal-probes.md` §1) uses another normalisation, one common scalar shift of the finite and target energies.
   Repair: write in the notes "after one common shift $c\ge0$ with $\mathsf H_k\ge-c$ for all $k$: the heats
   $\mathrm e^{-tc}\mathrm e^{-t\mathsf H_k}$ and $\mathrm e^{-tc}\mathrm e^{-tD}$ satisfy all hypotheses, (1) by homogeneity of the
   extended trace norm". Such a $c$ exists, because (1) bounds $\norm{\mathrm e^{-t\mathsf H_k}}$ for all large $k$ and finitely many
   $k$ remain.

2. **nit**, preamble, <1>1 to <1>3: "projection" is the database term `projection`, but it is neither cited nor declared. <1>1
   writes out the definition, so nothing is missing. Cite `\dref{projection}` and add the input, or leave it.

3. **nit**, <1>3 <2>3: the truth `mathlib-cfc-calculus` gives $(fg)(X)=f(X)g(X)$, and with $fg=gf$ this is the claim. The lemma
   `cfc_commute_cfc`, named in the step, is not among the declarations recorded in the truth. It exists (see below).

4. **nit**, `represented`: the interface uses $l$ for the smaller stage, the Lamport statement uses $m$ because $l$ is the filter
   elsewhere. The meaning is the same. The Lamport wording is the better one for the interface.

## Checked

**`conjugation`, the statement.**
- Trivial filter and empty index set: every limit holds. $C<0$ forces the index set to be empty. $C=0$ gives $W_i=0$, and $W=0$ if
  the filter is nontrivial. For $X=0$ all terms are $0$.
- The filter need not be countably generated: the proof takes no sequence, only finitely many eventual statements.
- Strong but not norm convergence: for the backward shift, $W_i=(S^*)^i\to0$ strongly with $\norm{W_i}=1$. For
  $X=\operatorname{diag}(2^{-n})$ the trace norm of $W_iX\adj{W_i}$ is $2^{1-i}\to0$, also numerically. With $W_i=S^i$, which tends to $0$
  only weakly, it is $2$ for every $i$. So strong convergence is the right hypothesis, and strong convergence of $\adj{W_i}$ is not
  needed.
- $0\le X\le\one$ enters only through <1>3. Steps <1>5 and <1>6 use $EX=XE$ and nothing else about $X$.

**`heat`, the statement.**
- Only $\norm{\Lambda_i}\le1$ is used, no partial isometry.
- $X_i$ may have infinite extended trace norm, or an infinite difference from $\Lambda_iX\adj{\Lambda_i}$, at some indices. The identity
  and the triangle inequality hold in $[0,\infty]$ at every index, and `extended-trace-norm.isometry` has no finiteness hypothesis.
- $\adj{(j_i\Lambda_i)}=\adj{\Lambda_i}\adj{j_i}$, so the order of the adjoints is right. `isometry` is used with $V=W=j_i$, as its type allows.
- $X_i$ needs no sign and no bound, so (3) holds for the unshifted source heats, since $D\ge0$ gives $0\le\mathrm e^{-tD}\le\one$.

**`heat_limit`, the statement.**
- I compared the structure field by field: `heat`, `heat_nonneg`, `heat_le_one`, `heat_injective`, the same four for `limitHeat`,
  `emb`, `limitEmb`, `extendedTraceNorm_limitHeat_ne_top`, `tendsto_extendedTraceNorm`. Every field is a datum, a hypothesis or the
  conclusion of `heat`, with the same parenthesisation and the same order of the difference.
- The four equalities are well typed. `K`, `G`, `𝓗` and `l` are parameters of the structure, so there is no cast. They fix all data
  fields and the rest are propositions, so `P` is unique: the given data are the heat limit.
- The `HeatLimit` asks for $0\le X_i\le\one$ and injectivity at every index, not eventually. The hypotheses do the same.

**`represented`, the statement.**
- $C<0$ is impossible, as $\NN$ is not empty. If $G=0$, all $K_k$ and $\Hlim$ are $0$. The ranges need not increase.
- The agreement can hold in the source. For $l\le k$, $j_l\psi=j_kV_{k,l}\psi$ lies in the range of $j_k$, and there $\sigma(a)j_k=j_ka$ for
  a stage $k$ element $a$. So $\sigma(\mathrm e^{-t\mathsf H_k})j_l\psi=j_k\mathrm e^{-t\mathsf H_k}\adj{j_k}j_l\psi$. The restriction to $l\le k$ is
  necessary, since for $l>k$ this fails in general.
- A model with increasing ranges is $Y_k=j_kX_k\adj{j_k}+(\one-j_k\adj{j_k})$. It satisfies all hypotheses. Its extended trace norm can be
  infinite for every $k$, which shows that only strong convergence can be claimed.

**Against the source.**
- (3) is `heat` at each fixed $t$, with hypothesis (1) second half as `hX` and the limit of `vector-limit` as `hJ`. Its conclusion
  `∀ ξ, Tendsto (fun k ↦ j k (Λ k ξ)) atTop (𝓝 (J ξ))` is `hJ` verbatim, and $\adj{\Lambda_k}\Lambda_k=P_k$ gives $\norm{\Lambda_k}\le1$.
- $J$ is a given datum and does not depend on $t$, so one $J$ serves all $t$.
- (4) is `represented`, and the conclusion of `heat` for `l = atTop` is its hypothesis `h3` verbatim. The uniform bound on the
  represented heats is a hypothesis in the source too.
- The modules of L60 that use a heat limit take only a term of `HeatLimit` at one temperature, plus a nontrivial filter in a few
  statements, which `atTop` on $\NN$ satisfies. Nothing is missing from `heat_limit`.
- A user must still supply, for the source heats: the common shift of finding 1, and from it $0\le X_i\le\one$ for **all** $k$; injectivity
  of $\mathrm e^{-t\mathsf H_k}$ and $\mathrm e^{-tD}$, which have the (possibly unbounded) inverse $\mathrm e^{tH}$; and
  $\xtnorm{\mathrm e^{-tD}}<\infty$, the trace class property of the source. The trace norm on $K_k$ is converted by
  `extended-trace-norm.finite_dim`.

**The proof.** I re-derived all steps.
- <1>2: the basis is finite and does not depend on the index, so a finite sum of null families suffices for any filter.
- <1>3: `limit_tail` gives $s\in(0,1]$ outside the spectrum. This is the condition of `energy-band` and of `heat-bands.regular`, so
  the band is a projection of finite rank and not the junk value.
- <1>5, <1>6: expanding $B$ gives $(UE)X\adj{(UE)}-(WE)X\adj{(WE)}$. The constants $2C^2$ and $2C\xtnorm{X}$ are right, also in
  $[0,\infty]$ with $0\cdot\infty=0$. On 2000 random complex examples of dimension at most 6 the identity held to $10^{-14}$, and the
  quotient of the two sides of <1>6 was at most $0.985$.
- <1>7: $\delta$ fixes $E$ before any index is chosen. $2C^2\delta\le\varepsilon/2$ and $2C\tau\delta'\le\varepsilon/2$. The bound is finite
  because $\tau<\infty$, and eventual bounds by every real $\varepsilon>0$ give the limit $0$ in $[0,\infty]$.
- <1>10, <1>11: the vector $j_m\psi$ is chosen before $k$. The strict inequality in the last step comes from the term
  $\varepsilon/3$, so $M=0$ is covered.

**Inputs.** Every declared input is used, each as its interface states it, and none is missing except the definition of finding 2.

## For the Lean prover

All names exist in Mathlib v4.36.0 or under `lean/`.
- <1>1: `IsStarProjection.norm_le` (the operator is an explicit argument).
- <1>2: `isStarProjection_iff_eq_starProjection_range` and `OrthonormalBasis.starProjection_eq_sum_rankOne` with
  `stdOrthonormalBasis` write $E$ as a finite sum of `rankOne`. Then use
  `InnerProductSpace.comp_rankOne`, `InnerProductSpace.norm_rankOne` and `tendsto_finsetSum`.
  `ContinuousLinearMap.tendsto_apply_of_tendsto_inner` of `FiniteRankWeakLimit.lean` is about one fixed operator on a varying vector,
  so it does not apply.
- <1>2, shorter: the private `extendedTraceNorm_comp_projection_le` in `Results/Limits/HeatTrace.lean:113` proves
  $\xtnorm{AE}\le\sum_a\norm{Ab_a}$, which also bounds $\norm{AE}$. It is private and `heat-trace` is not a declared input. Copy the
  argument, or ask the orchestrator to move it to a shared file.
- <1>3: `exists_extendedTraceNorm_tail_lt`, `isStarProjection_energyBand`, the second part of
  `finite_spectrum_of_extendedTraceNorm`, and `cfc_commute_cfc` (no continuity needed) with `cfc_id ℝ X`. The opening of
  `HeatLimit.eventually_traceNorm_mul_heat_lt` in `HeatTrace.lean` does exactly this set-up, including the `FiniteDimensional` instance.
- <1>4: `Filter.eq_or_neBot`, `tendsto_bot`, `le_of_tendsto'` and `ContinuousLinearMap.opNorm_le_bound`.
- <1>6 to <1>8: `extendedTraceNorm_comp_comp_le`, `extendedTraceNorm_isometry_comp`, and `extendedTraceNorm_isNorm` for the triangle
  inequality (`extendedTraceNorm_add_le` is private). There is no public lemma for a difference: use `(-1 : ℂ) • T` as
  `HeatTrace.lean` does. `ENNReal.tendsto_nhds_zero` is the criterion with `≤ ε`, where `ε = ⊤` is included.
- <1>9: a `CompleteSpace (K i)` instance is needed to state `(Λ i)†`. Use the `local instance` from `FiniteDimensional.completeSpace`
  as in `Defs/HeatLimit.lean` and `SmearedConvergence.lean`. Then it is an anonymous constructor with four `rfl`.
- <1>10: `tendsto_zero_iff_eNorm_tendsto_zero` passes from the extended norm to the limit in operator norm.
- <1>11: `Dense.tendsto_nhds_const_of_eventually_dist_le` of `DensePointwiseLimit.lean` for $f_k\zeta=Y_k\zeta-S\zeta$, limit $0$ and
  $K=C+\norm{S}$, where $C\ge0$ comes from `hY 0`. It replaces the whole $\varepsilon$ argument.
