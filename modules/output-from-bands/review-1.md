# Review 1 of output-from-bands
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). 2026-12-19.
Verdict: ACCEPT

No blocker, no major, no minor, 2 nits.

## Findings
1. **nit**, step <1>1 (b), used in <1>8 <2>3: the step is right and `energy-band` says it, but the Lean theorem
   `isStarProjection_energyBand` covers only thresholds outside the spectrum of the operator itself. In <1>8 the threshold
   $q$ is regular for $X$ and may be an eigenvalue of $X_i$. Repair: prove once that `energyBand X r` is a star projection
   for every self-adjoint `X` and every real `r`. If the indicator is continuous on the spectrum, the existing argument
   applies verbatim. If not, `cfc_apply_of_not_continuousOn` gives $0$, which is a projection too. No finiteness of the
   spectrum is needed.
2. **nit**, interface, input `limit_tail`: its type adds "so the ranges of the regular bands are dense together". That is
   neither part of the output `heat-bands.limit_tail` nor used as an input. The proof derives what it needs in <1>4.
   Repair: delete the clause.

## Checked
**Statement against the source.** (3), (4) and (5) of `thermal-probes.md` §2 at `7ca309f` are `HasWeakLimit`, `NoEscape` and
`FullOutput` for one label, with $r=\ee^{-\beta R}$ and $q=\ee^{-\beta M}$. The limit $M\to\infty$ of the limsup in (4) is
"$\exists q_0\,\forall q\le q_0$, eventually $\le\varepsilon$", for all $\varepsilon$. Both halves of (5) are there. Full output also
asks for a bound on $b$ and for two totally bounded sets. For `Θ := Unit` these are $\max(M,\norm{b})$ and one-point sets, so nothing is
added to (5). `thermal-probe-criterion` has `hw : HasWeakLimit B b` as a hypothesis, so `escape` gives (b) ⇒ (c), and `squares`
gives (c) ⇔ (d) there. Nothing it takes from here is missing or weaker.

**`escape`, every filter.** True. For $l=\bot$ the three hypotheses and both convergence fields hold trivially, and the bound and the
totally bounded sets do not involve $l$. So the removed hypothesis was not needed.

**`squares`, every filter, each direction.** True. From left to right only the two convergence fields are used, and for $l=\bot$ the
conclusion is trivial. From right to left `hB` gives the bound, which no limit along $l$ could give, and the rest is trivial for
$l=\bot$. `hB` is needed in this direction only.

**Uniqueness of $b$.** $\ip{\eta}{b\xi}$ for all $\xi,\eta$ determines $b$, so along a nontrivial filter $b$ is unique. Along $\bot$ every
$b$ is a weak limit, and then every $b$ is also a full output limit. No step uses uniqueness.

**Adjoints.** The definition has no adjoint clause and needs none. It quantifies over all pairs $\xi,\eta$, so exchanging them and
conjugating gives the limit of $\adj{B_i}$ (<1>9). No bound is used.

**Degenerate cases.** For $\Hlim=0$ or $K_i=0$ the projections are $0=\one$ and all estimates hold. <1>5 allows rank $0$. For $b=0$, <1>4 at
$c\xi=0$ is trivial. An empty index set is covered by the maximum in <1>10, and a negative $M$ by $M'=\max(M,0)$.

**Attempts to break it, computed** (`scratch/output-from-bands/review/test.py`). A 12-level heat, one extra finite-stage level with
heat $1/i$, and $j_i$ rotated so that its range does not contain that of $J$. A probe with limit block $b$ converges in all tests. If $B_i$
also maps the lowest level to the extra one, the weak limit is still $b$, but $\norm{(\one-\band{X_i}{q})B_i\band{X_i}{r}}=1$ for $q>1/i$, and
the output and $\adj{B_i}B_i$ both fail while $B_i\adj{B_i}$ converges. With the arrow reversed exactly the adjoint half fails. So both
halves of each condition are needed, and the outputs agree with the example.

**The new argument, <1>4.** Complete, with no hidden idea.
- Monotonicity comes from the functional calculus alone: $\chi_q\chi_s=\chi_s$ for $q\le s$, both continuous on the spectrum because
  both thresholds are regular.
- No band is commuted with $X$. $\norm{(\one-\band{X}{s})X}$ is the norm of the adjoint of $X(\one-\band{X}{s})$, which `limit_tail`
  and $\norm{T}\le\xtnorm{T}$ bound.
- $\zeta$ is chosen before $s$, so the bound $\varepsilon/(2(\norm{\zeta}+1))$ is legitimate. Dense range uses injectivity of $X$, which is in
  `heat-limit`.
- It passes from $s$ to all regular $q\le s$ by $(\one-\band{X}{q})\xi=(\one-\band{X}{q})(\one-\band{X}{s})\xi$.

**Transfer between the stages, <1>7.** Only $j_iu_i\to J\xi$ and the norm limit of the bands applied to $J\xi$ are used. $j_i$ is taken
out of the norm by isometry, so no relation between the ranges enters.

**Quantifiers in <1>8.** $s$ depends on $\xi,\varepsilon$. Then $q_0$ depends on $s,\varepsilon$ and $s'$ on $c\xi,\varepsilon$, and $q$ is a
regular point below both, which <1>2 gives. `NoEscape` holds at every $q\in(0,q_0]$, hence at this one, and at $r=s\in(0,1]$. Only finitely
many eventual statements are combined, all for fixed $s,q$.

**Constants in <1>8.** $\varepsilon\norm{\xi}+2M'\varepsilon$ for <2>3, one $\varepsilon$ more from $M'\norm{\xi}\varepsilon/(M'\norm{\xi}+1)$ in <2>4,
one from <2>5 and one from <2>2. The sum is $(\norm{\xi}+2M'+3)\varepsilon$, as claimed. The last choice of $\varepsilon$ gives the strict
inequality that `FullOutput` asks for.

**Weak to norm, <1>5.** A finite orthonormal expansion in $\ran{P}$. The vectors $\adj{J}v_i$ need not be bounded for this, and no
compactness is used.

**`squares`, <1>12 to <1>14.** Re-derived, including the identity
$\ip{z}{j_i\adj{S}T\adj{j_i}y}=\ip{j_iS\adj{j_i}z}{j_iT\adj{j_i}y}$ and the substitution $C_i=\adj{B_i}$, $c=\adj{b}$, which turns
$\adj{C_i}C_i$ into $B_i\adj{B_i}$. <2>2 of <1>14 uses <1>9 for the adjoint half, as it must.

**Inputs.** Every declared input is used, each within its statement, and nothing undeclared is used. The hypotheses $0\le X\le\one$ and
$\xtnorm{X}<\infty$ of the `heat-bands` inputs are fields of `HeatLimit`. Of `heat-bands.bands` only the norm limit is used. The finite
rank comes from `heat-bands.regular`.

**Prose.** Agrees with the Lamport proof step by step.

## For the Lean prover
All checked to exist in Mathlib v4.36.0 or under `lean/`. The outputs of `heat-bands` and `heat-functions` are not in Lean on `main` yet.
- <1>1: `IsStarProjection.one_sub`, `IsStarProjection.norm_le` (the element is an explicit argument), and finding 1.
- <1>2: `Set.Icc_infinite`, `Set.Infinite.exists_notMem_finite`.
- <1>3: `cfc_mul`, as in the proof of `isStarProjection_energyBand`. The continuity of the indicator is inside that proof. Take it out
  as a lemma, since <1>3 needs it at two thresholds.
- <1>4: `IsSelfAdjoint.denseRange_of_injective` (`CftAnyons/ForMathlib/ContinuousLinearMapBounds.lean`), `DenseRange.exists_dist_lt`,
  `ContinuousLinearMap.adjoint_comp`, `CftAnyons.extendedTraceNorm_isNorm`.
- <1>5: `stdOrthonormalBasis`, `OrthonormalBasis.sum_repr'`, `tendsto_finsetSum` (the additive form of `tendsto_finsetProd`). As an
  alternative, `isStarProjection_iff_eq_starProjection` and `OrthonormalBasis.starProjection_eq_sum_rankOne`.
- <1>6: `LinearIsometry.adjoint_comp_self`, `LinearIsometry.norm_map`, `LinearIsometry.norm_toContinuousLinearMap_le`,
  `ContinuousLinearMap.adjoint_inner_left`, `ContinuousLinearMap.adjoint_inner_right`. The adjoint is a `LinearIsometryEquiv`, so its
  norm is `LinearIsometryEquiv.norm_map`.
- <1>9: `inner_conj_symm`.
- <1>10: `totallyBounded_singleton`, or `Set.Finite.totallyBounded` for the range over `Unit`.
- <1>12, <1>13: `Filter.Tendsto.inner`, `norm_sub_sq` with `inner_re_symm`, `inner_self_eq_norm_sq`,
  `tendsto_iff_norm_sub_tendsto_zero`.
- State <1>8, <1>12 and <1>13 for a general family `C` and limit `c`, as the proof does. Each is used for `B` and for its adjoint.
- The definition files give `CompleteSpace (K i)` by a `local instance`, so the result file must repeat it.
