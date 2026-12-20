# Review 1 of eigenvalue-compression
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). Date 2026-12-20.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, remark after the proof: "the other implication fails for $g<0$" is true but not sharp. It also fails at $g=0$: for
   $D=\operatorname{diag}(0,-1)$ and $\Omega=e_0$ one has $\lowe{D}{1}=0\ge0$, while the form is $-1<0$ at $e_1$. So `gap` needs exactly
   $g>0$. Say "fails for every $g\le0$". The statement and the proof are not affected.
2. **nit**, <1>10 and the interface: <1>10 is proved for every real $g$ and every vector $\Omega$, without $\norm{\Omega}=1$ or
   $D\Omega=0$, but the output `gap` has all three hypotheses. `STRANDS.md` sketches for refinement-gap a direct argument on the complement
   of $\adj{U}(\Omega'\otimes\omega)$. That vector is in general neither a unit vector nor a zero vector of $D_n$, so `gap` does not
   apply to it. The route through `step` (see "What the source needs") uses only the outputs as they are. If the orchestrator prefers
   the direct route, make <1>10 a public theorem or a further output.
3. **nit**, interface, `notes`: "as the modules refinement-gap and refinement-heat state it" refers to modules that do not exist yet.
   Write "will state it".

## Checked

**Truth of the outputs, before reading the proof.** 20000 random trials in dimensions 0 to 4 for $K$ and 1 to 4 for $H$
(`scratch/eigenvalue-compression/review/check.py`). Half of them have integer eigenvalues in $[-2,2]$, hence repeated, zero and negative
ones. No violation of any output. This is a floating-point check with tolerance, not a proof.

- monotone: $B=A+PP^*$ with $P$ of every rank, including $0$.
- compression: the index runs over $j<\dimn{K}$, with $K=H$ included. For $K=0$ there is no index.
- affine: $a\in\{0,0.3,1,2.5\}$. The hypothesis $a\ge0$ is needed, since $a<0$ reverses the order. At $a=0$ both sides are $b$.
- step: $D$ was built so that the hypothesis holds exactly, with $\varepsilon\in\{0,0.1,1.5\}$ and $B$ of any sign. Equality occurs
  in 2889 of 13514 cases. The range $j<\dimn{K}$ is needed: for $K=\CC$, $H=\CC^2$, $B=\operatorname{diag}(0,5)$, $W=e_0$, $D=0$,
  $\varepsilon=0$ and $j=1$ the junk value $\lowe{D}{1}=0$ would give $6\le1$.
- gap: both sides of the equivalence were computed separately and agreed in all cases, including $g$ equal to an eigenvalue, and
  $\lowe{D}{0}=0$ held whenever the form side did. By hand: if $0$ has multiplicity two, then $\lowe{D}{j}\le0$ for $j=1$ and the form
  vanishes at a second zero vector, so both sides fail. If $D$ has a negative eigenvalue, $0$ is not the lowest and again
  $\lowe{D}{1}\le0$, so both sides fail. For $\dimn{H}=1$ both sides are vacuously true and $\lowe{D}{0}=0$.

**The types.** They say what the TeX statements say. `bottomEnergy` is used only below the dimension. `W† ∘L W = 1` is the first form in
the definition of isometry and the convention of `bottom-energies.band`. `≤` is the Loewner order of the database.

**What the source needs.** `step` is ⟨1⟩1 at $p=1$: $K=K_n$, $H=K_m\otimes F_n$, $W=U_n$, $B=B_n$, $\varepsilon=\epsilon_n$.
Dividing by $1+\varepsilon>0$ gives $1+\lowe{D_n}{j}\ge a_n(1+\lowe{B_n}{j})$, in the same direction and for every eigenvalue of $D_n$. Nothing
is assumed beyond the source. In particular no positivity, and neither the condition on the image of $U_n$ nor the one on punctures
is used.

- ⟨1⟩2, one step and iteration: $\Omega'\otimes\omega$ is a unit zero vector of $B_n$. From the form bound $\min(g',\gamma n)$ on its
  complement, `gap` gives $\lowe{B_n}{j}\ge\min(g',\gamma n)$ for $1\le j<\dimn{H}$. Then `step` gives
  $\lowe{D_n}{j}\ge a_n(1+\min(g',\gamma n))-1$ for $1\le j<\dimn{K_n}$. If this number is positive, as (3) ensures along the chain, `gap` for
  $D_n$ returns the form bound and $\lowe{D_n}{0}=0$. The outputs suffice in this form.
- ⟨1⟩3: for $s\ge0$, `step` gives $\ee^{-s\lambda_j(D_n)}\le\ee^{s(1-a_n)}\ee^{-sa_n\lambda_j(B_n)}$ for $j<\dimn{K_n}$. Extending the sum to
  $j<\dimn{H}$ needs $\dimn{K_n}\le\dimn{H}$ and positive terms only. The trace formula $\Tr\ee^{-sT}=\sum_j\ee^{-s\lambda_j(T)}$ is not
  here. It needs the second half of `bottom-energies.order` in the next module.

**Every step.**

- <1>1: $V\cap\orth{E}=0$ and the two dimension formulas give the claim. $V$ need not be invariant, and $c$ is arbitrary.
- <1>2: the level $c=\lowe{B}{j}$ is attained by the order criterion at $c$ itself, for $j<\dimn{H}$. Self-adjointness of $A$ is needed
  and assumed.
- <1>3, <1>4: $W$ is injective on every subspace, so $\dimn{W(L)}=\dimn{L}>j$. The form on $W(L)$ is the form of $\adj{W}TW$ on $L$ with the
  same norm. The order criterion for $T$ is used at $j<\dimn{K}\le\dimn{H}$.
- <1>5 to <1>8: $\mu\mapsto(\mu-b)/a$ is a bijection of the real levels for $a>0$, also for $\mu$ that are not eigenvalues, where
  both kernels are $0$. The case $a=0$ is treated separately, as it must be. $\specle{b\one}{c}$ is $H$ or $0$ according to $b\le c$ or not.
- <1>9: the four relations hold with the stated spaces: affine on $H$ (with $j<\dimn{H}$), compression, monotone on $K$, affine on $K$.
- <1>10: for $c<g$, $x\mapsto\ip{\Omega}{x}$ is linear (second slot) and injective on $\specle{D}{c}$. The strict inequality for all
  $c<g$ gives $g\le\lowe{D}{j}$.
- <1>11: the form is nonnegative on all of $H$ by the splitting along $\Omega$. This uses $\norm{\Omega}=1$, $D\Omega=0$ and
  self-adjointness. Then $\specle{D}{c}=0$ for $c<0$.
- <1>12: the order criterion is applied at $j=1$ only after $1<\dimn{H}$ is known. $\Omega\in\specle{D}{c}$ needs $c\ge0$, and
  such $c<g$ exist because $g>0$. The limit is in $c\norm{x}^2$ for fixed $x$.

No step needs an idea that the proof does not give.

**Inputs.** All eight declared inputs are used, and nothing else. `bottom-energies.order` is used only in its first half and only for
$j<\dimn{}$ of the space concerned. `form_le` and `form_gt` are used for self-adjoint operators on finite-dimensional spaces, and
`form_gt` only for nonzero vectors. The definition bottom-energy enters through its symbol. The two Mathlib facts of <2>2 in <1>1 exist
with the stated content: `Submodule.finrank_add_finrank_le_of_disjoint` (`LinearAlgebra/FiniteDimensional/Lemmas.lean`) and
`Submodule.finrank_add_finrank_orthogonal` (`Analysis/InnerProductSpace/Projection/FiniteDimensional.lean`).

## For the Lean prover

All names below were found in Mathlib v4.36.0 or under `lean/`. None was elaborated in a proof here.

- `bottomEnergy_le_iff` and `finrank_le_finrank` in `Results/Carrier/BottomEnergies.lean` are private. Restate the first in one line:
  `(bottomEnergy_spec T hT ⟨j, hj⟩).1 c`. The second is the model for <1>1. The count `key` inside
  `finrank_spectralSubspaceLE_of_gap` (`SpectralGap.lean`) has the same first half.
- <1>2: `ContinuousLinearMap.le_def` and `ContinuousLinearMap.IsPositive.re_inner_nonneg_right`.
- <1>3, <1>4: `IsSelfAdjoint.adjoint_conj`, `ContinuousLinearMap.norm_map_iff_adjoint_comp_self`,
  `ContinuousLinearMap.adjoint_inner_right`, `Submodule.equivMapOfInjective` with `LinearEquiv.finrank_eq`, and
  `LinearMap.finrank_le_finrank_of_injective`. The proof of `abs_bottomEnergy_sub_le_of_band` has `hC`, `hinj`, `hjH` and the dimension
  equality ready to copy.
- <1>5: two inclusions with `iSup₂_le` and `eigenspace_le_spectralSubspaceLE` avoid reindexing the supremum. Use
  `Module.End.mem_eigenspace_iff`.
- <1>6, <1>7: `eq_of_forall_ge_iff`. Self-adjointness of $aT+b\one$: `IsSelfAdjoint.smul`, `IsSelfAdjoint.all`, `IsSelfAdjoint.add`,
  `IsSelfAdjoint.one`.
- <1>7: no computation of eigenspaces is needed. The form of $b\one$ is $b\norm{x}^2$, so `form_le` gives $\specle{b\one}{c}=0$ for $c<b$,
  and <1>1 with $V=H$ gives $\specle{b\one}{b}$ full dimension.
- <1>10: instead of the injective map to $\CC$, use that $\specle{D}{c}$ is disjoint from `(ℂ ∙ Ω)ᗮ`
  (`Submodule.mem_orthogonal_singleton_iff_inner_right`), then the two dimension facts of <1>1 and `finrank_span_singleton`. This
  needs $\Omega\ne0$, which holds in `gap`. Close with `le_of_forall_lt`.
- <1>11: `Module.finrank_pos_iff_exists_ne_zero`.
- <1>12: `Submodule.eq_of_le_of_finrank_le` for $\CC\Omega=\specle{D}{c}$. The limit can be avoided: if $x\ne0$ violates the bound, take
  $c=\max(0,\RePart\ip{x}{Dx}/\norm{x}^2)<g$ in <2>3, which is strict there.
