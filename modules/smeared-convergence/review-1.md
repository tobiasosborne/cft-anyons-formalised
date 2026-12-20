# Review 1 of smeared-convergence
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). 2026-12-20.
Verdict: ACCEPT

The output is true exactly as stated, for every filter, every parameter type and every real bound `M`. Every step is correct
as written, and none needs an idea that the proof does not give. The one minor concerns a sentence about coverage in the
interface notes of L60, not the statement or the proof.

## Findings

1. **minor**, interface notes, not a step: the source has an input label $s$ and an output label $r$ and claims (5) for
   $A_k(f)\colon K_{s,k}\to K_{r,k}$, uniformly on compact sets of kernels. The reduction to one label is not complete with the
   present outputs. `thermal-sectors.transfer` (iii) is stated for `Θ = Unit` only, so it does not carry the uniformity in
   $\theta$ back to the rectangular probe. Also, no output says that the smearing of $\tilde B(x,y)=(0,Bx)$ under $X\oplus X'$ is
   the block operator of $\int f(t)\,U^{X'}_tBU^X_{-t}\,dt$. Both are short: $U^{X\oplus X'}_t=U^X_t\oplus U^{X'}_t$ is already
   proved privately in `ThermalSectors.lean` (`stripUnitary_comp_of_comp_eq`, line 290), and the norms of block vectors are
   those of the components.
   Repair: say in the notes that this output is the one-label form, and that the two-label form needs these two facts. Add them
   to `thermal-sectors` or `smeared-products` when a later module wants the rectangular, uniform statement. Nothing changes here.

2. **nit**, remark (2) and step <1>4 <2>2: the interface now declares `extended-trace-norm.norm` (input `trace_norm`), but the
   remark still calls it undeclared, and the step names it in words. Cite it as `\mref{extended-trace-norm.norm}` in <2>2 and
   drop the first sentence of the remark.

3. **nit**, steps <1>6, <1>7: `\Ug` is used throughout, but `strip-unitary` is not among the declared definitions. It comes in
   only through `time-translate`. Add it to the inputs, since the Lean statement of <1>6 is about `stripUnitary`.

4. **nit**, statement and <1>13: the interface writes $S$ as a `Finset Θ`, the TeX as a finite $S\subset\Theta$. This is the same
   thing. The sum in $L$ is `∑ σ ∈ S, ∫ t, ‖f σ t‖`, with no decidability needed.

## Checked

**The statement, before the proof.**

- *Trivial filter.* The fields `tendsto` and `tendsto_adjoint` hold for free. The bound and the two total boundedness fields do
  not mention `l`; they follow from $\norm{f_\theta}_1\le L$ and from the Lipschitz bound on the limit side. If `l = ⊥`,
  `HasWeakLimit B b` holds for every `b`, and the output then holds for every `b` as well, without contradiction, because each
  `b` is a given operator with its own norm. No step uses uniqueness of a limit or `l.NeBot`.
- *Bound.* `‖b‖ ≤ M` is not assumed and can fail for `l = ⊥`. The proof uses $N=\max(M,\norm{b})$. `M < 0` forces an empty
  index type, and $N\ge0$ still holds. The family is bounded in $L^1$ by the net for $\delta=1$. For `Θ` empty, `S = ∅`.
- *Adjoints.* `HasWeakLimit B b` is quantified over all pairs $(\xi,\eta)$. Exchanging them and conjugating gives the weak limit
  of $B_i^\dagger$ to $b^\dagger$, so no extra hypothesis is missing.
- *Quantifiers.* In the two convergence fields the index set is chosen after $\xi$ and $\varepsilon$ and before $\theta$. <1>11 has this
  order: $S$ and the choice $\theta\mapsto\sigma$ depend on neither $i$ nor the eventual set.
- *Total boundedness in $L^1$ is needed.* Take $\mathcal H=K_i=G=\mathbb C^2$, $X=\mathrm{diag}(1,e^{-1})$,
  $X_i=\mathrm{diag}(1,e^{-1-1/i})$, $B_i=b$ the swap, and all translates $f_\theta=f(\cdot-\theta)$, $\theta\in\mathbb R$, with
  $\hat f(1)\ne0$. The kernels are bounded in $L^1$. The matrix elements differ by about
  $|\hat f(1)|\,|e^{i\theta(1+1/i)}-e^{i\theta}|$, whose supremum over $\theta$ is $2|\hat f(1)|$ for every $i$. So the field `tendsto`
  fails. On the limit side the orbits of a bounded family are in this example still totally bounded: the hypothesis is needed for the
  uniform convergence.
- *Numerical test* (`scratch/smeared-convergence/review/check.py`): five physical levels with energies shifted by $O(1/k)$, one
  level escaping at energy $k$ with matrix elements of order one in both directions, $j_k$ tilted against $J$, Gaussian kernel. At
  $k=1024$ the unsmeared error on a physical vector stays at 0.273, the smeared errors are 0.0023 and 0.0024 (adjoint), the
  supremum over translates with $|\theta|\le3$ is 0.0036 and 0.0031, and the supremum over $\theta\in[0,10k]$ stays near 1.8.

**Against the source** (`thermal-probes.md` §3, first paragraph, unchanged since 7ca309f). (5) for $A_k(f)$ with target $a(f)$, with
adjoints, is the two convergence fields. Norm-compact sets of kernels are totally bounded families, so the output covers them.
The norm bound on time translates of smeared probes at the end of the paragraph belongs to `smeared-probe`, not here. The form is
the right one for the second paragraph: `output-words.product` takes two `FullOutput` hypotheses over `Θ` and `Θ'` and returns one
over `Θ × Θ'`, and `heat-trace.limit` and `heat-trace.scalar` take a `FullOutput` hypothesis over any type. So a product kernel
$f_1(t_1)\cdots f_m(t_m)$, uniformly in each factor, follows by iteration. General kernels remain with `smeared-products`.

**The steps**, each re-derived.

- <1>3: $\hat g$, $d$, $u$, $r$ are continuous on $\mathbb C$, as $d\ge\delta>0$. $|r|\le\varepsilon$ everywhere, since $0\le p(z)\le|z|$ and
  the second factor is in $[0,1]$ for $|z|<\delta$ and $0$ otherwise. No information on the spectrum is needed (the identity and the
  bound were also tested at 20000 random points). $\hat g$ is the function `z ↦ IccExtend g z.re` of the inputs.
- <1>4: the order of choices is $\varepsilon_1$, then $(A,R)$, then $s$ with $\norm{X(1-P)}<\varepsilon_1/(\norm A+1)$, then the index set.
  $A$ depends on $\varepsilon_1$ only, so there is no circle. The proof needs $AX(1-P)$ with $1-P$ on the right, which is the form of
  `heat-bands.limit_tail`. So no commutation of $P$ with $X$, $A$ or $R$ is used. `heat-bands.regular` applies, as $s>0$ is regular.
  The weak-to-norm step is a finite sum of null terms, valid along any filter. The total is $<\varepsilon/3+2\varepsilon/3$.
- <1>6: `smeared-probe.eigenvector` at time $-t$ gives $e^{it\log y}=e^{-itE}$. The interval $[-T,T]$ is symmetric, so
  `heat-functions.unitary` may be read at $-t$. The norm on $K_i$ equals the norm in $G$ after $j_i$, which is where the term
  $\norm{J\xi-j_ij_i^\dagger J\xi}$ comes from.
- <1>7: the finite-stage heats satisfy all hypotheses of `smeared-probe.multiplier`, with `trace-in-bases.finite` for the trace norm.
  Only its first part is used there, since $u_i$ is not an eigenvector of $X_i$. $T$ is chosen first, from $h$, $N$ and $\norm\xi$,
  then $\varepsilon_1$, then the index set. $j_i^\dagger j_i=1$ enters in <2>5, when $j_ig(X_i)j_i^\dagger$ acts on $v_i=j_iC_iu_i$. The
  range of $J$ need not contain $v_i$: only $w_i=J^\dagger v_i$ enters behind $Jg(X)J^\dagger$. Signs and exponents agree with the Lean
  types, and $\hat g$ is the same function at the stages and on the limit.
- <1>8: $\norm{D_i(h)}\le2N\norm h_1$ for all $i$, and the eigenvalues in `smeared-probe.eigenvectors` are in $(0,1]$, so $E=-\log y$ is real.
- <1>9 to <1>11: constants $N\norm\xi$ and $2N\norm\xi$, with $\delta=\varepsilon/(4(N\norm\xi+1))$ giving less than $\varepsilon/2$.
- <1>12 to <1>14: conjugation keeps the $L^1$ distances and the sets $S$. The five fields are matched one by one.

**Inputs.** Every declared input is used, and each only as its interface states it. The only entry used and not declared is the
definition in finding 3. All Mathlib names in the remark exist at the given lines with the stated content, and so do the two library
declarations. `python3 scripts/db.py check` passes.

## For the Lean prover

All names were found in the sources. Library paths are under `lean/CftAnyons/`.

- <1>1: `LinearIsometry.opNorm_toContinuousLinearMap_le_one`, `LinearIsometry.norm_adjoint_toContinuousLinearMap_apply_le`
  (`ForMathlib/CfcIsometryComp.lean:41, 48`).
- <1>2: `hasWeakLimit_adjoint` is private in `Results/Limits/OutputFromBands.lean:58`, and that module is not an input here. Copy its
  six lines, or ask the orchestrator to move it next to `HasWeakLimit`.
- <1>4 <2>3: `ContinuousLinearMap.tendsto_apply_of_tendsto_inner` (`ForMathlib/FiniteRankWeakLimit.lean:24`) with `T = energyBand X s`.
  It needs only the finite-dimensional range from `finite_spectrum_of_extendedTraceNorm`. So neither the projection property nor the basis is needed.
- <1>5: `Integrable.indicator` with `tendsto_integral_of_dominated_convergence`. Alternatively `tendsto_setIntegral_of_antitone`
  (`MeasureTheory/Integral/Bochner/Set.lean:293`) for the sets $\{|t|>n\}$, whose intersection is empty, with `integral_indicator` (line 181).
- <1>7 <2>2: `norm_integral_le_of_norm_le` takes the bound almost everywhere and asks integrability of the bound only.
- <1>7 <2>5: `HeatLimit.tendsto_cfc` with `isCompact_singleton`.
- <1>8: `Dense.tendsto_nhds_const_of_eventually_dist_le` (`ForMathlib/DensePointwiseLimit.lean:25`) with `K = 2N‖h‖₁` and `y = 0` does
  the $\varepsilon/2$ argument. Its dense set is the span. For the span itself use `Submodule.span_induction`, or `Submodule.span_le` as the proof does.
- <1>11 <2>2: `Filter.eventually_all_finset` (`Order/Filter/Finite.lean:258`).
- <1>12: integrability of the conjugate kernel is `(RCLike.conjLIE (K := ℂ)).integrable_comp_iff.mpr`, as in
  `Results/Limits/SmearedProbe.lean`, in the proof of `adjoint_smearedProbe`.
- <1>12 to <1>14: prove one private statement for data and a family (total boundedness and uniform convergence) and apply it twice. Rewrite
  the adjoint fields with `adjoint_smearedProbe` first. `OutputWords.lean` does the same with its private `HalfOutput`.
