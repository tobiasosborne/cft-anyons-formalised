# Review 1 of refinement-gap
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). Date 2026-12-20.
Verdict: ACCEPT

## Findings

No blocker, no major.

1. **minor**, interface, outputs `step` and `chain`, and the final QED: the binding TeX statements end with "$0$ is a simple eigenvalue,
   $D\ge0$" (and for `chain` "all other eigenvalues are at least $r(1+g_*)-1$"). The Lean types contain only the form bound. This sentence
   is what PR95.1 asserts, and <1>3 proves it, so it should not get lost. Repair: add to the conclusion of `step`
   `0 ≤ D ∧ LinearMap.ker (D : K →ₗ[ℂ] K) = ℂ ∙ Ω`, and the same for `D k` in `chain`, or make <1>3 a further output of the module.
   The clause on the other eigenvalues can be stated as `∀ j, 1 ≤ j → j < finrank ℂ (K k) → r * (1 + gstar) - 1 ≤ bottomEnergy (D k) j`,
   which is `eigenvalue-compression.gap` read from the form to the eigenvalues.
2. **nit**, output `product`: the hypotheses are asked for all $k\in\mathbb N$, whereas `chain` has data only for $k<L$. A finite chain
   must first be extended by $n_{k+1}=n_k/\beta$ and $\varepsilon_k=0$ before `product` applies. This is always possible, so nothing is
   false. More convenient for the user: ask $n_k\le\beta n_{k+1}$ only for $k+1<m$ and the two bounds on $\varepsilon_k$ only for $k<m$
   (and $n_0\ge n_*$ as now). The proof does not change, except for finding 3.
3. **nit**, <1>11<2>3: `Real.prod_one_add_le_exp_sum` assumes $0\le f_i$ for every index and not only on the finset. With the present
   interface this is `hε0`. If finding 2 is adopted, use `Finset.prod_le_prod₀` with `Real.add_one_le_exp` and `Real.exp_sum`.
4. **nit**, output `product`: the type states only $r\prod\le1$. The TeX also has $\prod\le\exp(\dots)$ and $r>0$. The first is equivalent
   and the second is `Real.exp_pos`, so there is no semantic difference.
5. **nit**, interface: `bottom-energy` is a declared definition that the proof uses only through the macro \lowe. Cite \dref{bottom-energy}
   in <1>6<2>4.
6. **nit**, <1>6 and <1>7: the new constants are called $\gamma$ and $\gamma_k$, while $\gamma$ is the detail cost in the source and in the
   notes of the interface. Nothing is ambiguous within the proof.

## Checked

**Truth of the outputs, before reading the proof.** Script `scratch/refinement-gap/review/check.py`, random complex matrices. No violation
beyond rounding ($5\cdot10^{-15}$). This is a floating-point check, not a proof.

- `tensor`: 4000 trials, $\dim E,\dim F\le4$ with dimension 1 included, $g,c\in\{0,0.3,1,2.5\}$. Both the bound on the complement and the
  bound of <1>4 for every $z$ hold. By hand: a second zero vector of $D$ violates the form bound if $g>0$, so degeneracy is excluded. At
  $g=0$ it is allowed, and then $\min(g,c)=0$ and only $B\ge0$ is claimed. $c=0$ is the same. If $\dim E=1$ or $\dim F=1$, one of the two
  bounds is empty and the minimum is only weaker than the truth. $B(\Omega\otimes\omega)=0$ needs only the two zero vectors.
- `step`: 3248 instances with a random isometry, not surjective in general and biased towards $\Omega'\otimes\omega$, and $D$ built from
  the least operator that satisfies (1), raised until $0$ is an eigenvalue. Then the form bound was compared. No positivity of $D$ is
  assumed, and none is needed.
- `step`, strictness: $1+\varepsilon<1+\min(g',c)$ cannot be weakened to $\le$. Take $F=\CC$, $D'=\operatorname{diag}(0,5)$,
  $g'=c=\varepsilon=5$, $U=\one$ and $D=\operatorname{diag}(-5/6,0)$ with $\Omega=e_1$. Then (1) holds, the claimed bound is $0$, and the
  form at $e_0$ is $-5/6$. The proof uses the hypothesis once, to apply `eigenvalue-compression.gap` with a positive constant.
- `step`, $\dim K=1$: the complement is $0$, and `codim_one` has no index. $K\ne0$ because $\Omega$ is a unit vector.
- `chain`: 2281 chains with $L\le4$, against both the stated constant and the sharper one of <1>8. $L=0$ asks $r\le1$ and gives the base
  bound, since $r(1+g_*)-1\le g_*\le g$.
- `chain`, $r$: all factors are at least $1$, so every partial product is at most the full one, and $r\prod_{k<L}(1+\varepsilon_k)\le1$ with
  $r>0$ controls all of them. The counterexample in the notes without $r>0$ is correct: $r=-1$, $g_*=-3$ gives $r(1+g_*)-1=1$, and the base
  is only known to have the bound $g\ge-3$. With $r>0$, $1+g_*>1/r\ge1$, so $g_*>0$ and $c_k>0$ need not be assumed.
- `chain`, $c_k<g$: harmless. The induction carries $\gamma_k\le g_*\le c_k$ and never the larger $g$, so the minimum is always $\gamma_k$.
- `product`: 20000 trials, with $C=0$, $m=0$ and $\beta$ up to $0.97$. Directions re-derived: $n_*\le\beta^kn_k$, so
  $n_k^{-\delta}\le\beta^{k\delta}n_*^{-\delta}$, and the geometric sum is at most $1/(1-\beta^\delta)$.

**What the source needs.** Compared with `refinement-energy.md` §1 at 3f1acb2 and the second bullet of its review.

- The conclusion is the gap clause of PR95.1 at $p=1$. `gap` translates between the form bound and "simple zero, all other joint
  eigenvalues at least $g$" for $g>0$, which is the source's hypothesis on the base.
- $r$: the source takes any positive lower bound for the products of the $a_n$ along predecessor chains, the empty one included. For one
  chain this is $r>0$ and $r\prod(1+\varepsilon_k)\le1$.
- $c_k=\gamma n_{k+1}\ge\gamma n_*\ge g_*$, because every size after the base of a chain is a nonbase size. Base: $g\ge g_*$.
- The schedule: every nonbase size has a finite predecessor chain from a base size, and the `chain` output at $k=L$ for that chain gives the
  claim at this size with the common $r$ and $g_*$. A base size is the case $L=0$. So the abstract form is enough, with the bound uniform.
- The zero vector: the source's unit ground subtraction puts a unit zero vector into the unit space at each size. Taking it as $\Omega_k$
  gives "the same unit zeros are simple".
- The number operator: nonnegative integer eigenvalues and one zero vector give $N\ge1$ on its complement. The module assumes no more.
- Not assumed here although the source has it: the multiplicity bound on $\ker(N_n-l)$ (only for the heat bound), the inclusion of
  $K_m\otimes0_n$ in the image and the puncture condition on $V_n$ (only for (4) and later sections), and $\alpha n\le m$. The source's
  step ⟨2⟩2 does not use them either. Nonnegativity of the predecessor is a hypothesis of ⟨2⟩2. Here it follows from the form bound with
  $g'\ge0$.
- Assumed here and not in the source: nothing.
- `product` is (2) at $p=1$. Its $n_k$ is the larger size of step $k$, which agrees with $\epsilon_n\le Ln^{-\delta}$ for the step that
  ends in $n$. So its $n_0$ is the first nonbase size and is at least $n_*$, as the notes say.

**The proof.** Every step was re-derived. No step needs an idea that is not given.

- <1>1 to <1>3: correct for real $h$ of any sign in <1>1. Only <1>3 needs $h>0$.
- <1>4<2>3: expanded by hand. The terms $g(\one-P)\otimes\one+c\,\one\otimes(\one-p)$ reassemble, and
  $(\one-P)\otimes\one+\one\otimes(\one-p)-(\one-P)\otimes(\one-p)=\one-P\otimes p$. All five coefficients are nonnegative for $g,c\ge0$.
  Subtracting $\mu(\one-P_q)$ as an operator gives the bound for every $z$.
- <1>6: $\ip{\adj{U}q}{x}=\ip{q}{Ux}$ is used in the right order. `codim_one` is applied to $v=\adj{U}q$ with no condition on $v$, as its
  interface allows ($v=0$ included). `gap` is applied in the direction from eigenvalues to the form with $\norm{\Omega}=1$,
  $D\Omega=0$ and $\gamma>0$, as its interface asks.
- <1>7, <1>8: $m_{k+1}\le1/r<1+g_*$ is the strict hypothesis of `step` at stage $k$, and the new constant is $\gamma_{k+1}$. All data are used
  only for $k\le L$ or $k<L$ as declared.
- <1>10, <1>11: correct, with positive bases for all real powers.

**Inputs.** Both module inputs are used, each once, and as stated. The definitions are used (finding 5 for `bottom-energy`). No truth is
used. The cited facts exist with the stated content: `TensorProduct.mapL_nonneg` (its completeness hypotheses hold in finite dimension),
`Real.rpow_pos_of_pos`, `Real.rpow_lt_one`, `Real.rpow_le_rpow_of_nonpos` ($0<x\le y$, $z\le0$ gives $y^z\le x^z$),
`Real.prod_one_add_le_exp_sum` (finding 3).

## For the Lean prover

All names were looked up in Mathlib v4.36.0 or under `lean/`. Nothing was compiled.

- Closest pattern for <1>4: `lean/CftAnyons/Results/Limits/ProtectedBand/Band.lean`, lines 112 to 150. It splits `1 - mapL P p`, moves
  real scalars through `mapL` with `algebraMap_smul`, and concludes with `TensorProduct.mapL_nonneg`.
- Tensor operators (`Mathlib/Analysis/InnerProductSpace/TensorProduct.lean`): `ContinuousLinearMap.rTensor_tmul`, `lTensor_tmul`,
  `rTensor_one`, `lTensor_one`, `rTensor_sub`, `lTensor_sub`, `rTensor_comp_lTensor` (`f.rTensor H ∘L g.lTensor E = mapL f g`),
  `TensorProduct.mapL_tmul`, `mapL_add_left`, `mapL_add_right`, `mapL_smul_left`, `mapL_smul_right` (scalars in ℂ), `mapL_mul`,
  `adjoint_mapL`, `inner_tmul`, `norm_tmul`. Library: `TensorProduct.mapL_one_one`, `mapL_sub_left`, `mapL_sub_right`.
- Operators on a tensor product are equal if they agree on `x ⊗ₜ y`: `ContinuousLinearMap.coe_inj.mp` and `TensorProduct.ext'`, as in the
  proof of `mapL_sub_left`. This gives <1>4<2>2 and <1>4<2>3.
- $P_u$ is `InnerProductSpace.rankOne ℂ u u` with `InnerProductSpace.rankOne_apply`. `InnerProductSpace.isStarProjection_rankOne_self`
  (for `‖u‖ = 1`), `IsStarProjection.one_sub` and `IsStarProjection.nonneg` replace <1>1<2>3 and <1>2.
- Forms with real scalars, `lean/CftAnyons/ForMathlib/LoewnerForm.lean`: `ContinuousLinearMap.re_inner_real_smul_apply`,
  `re_inner_real_smul_one_apply`, `isSelfAdjoint_real_smul`, and `le_of_re_inner_le` for <1>1.
  Reading an inequality as forms: `ContinuousLinearMap.le_def` with `ContinuousLinearMap.IsPositive.re_inner_nonneg_right`.
- The decomposition $x=\ip{u}{x}u+y$ of <1>1 is written out in the private lemma `bottomEnergy_zero_eq_zero` of
  `lean/CftAnyons/Results/Reconstruction/EigenvalueCompression.lean`.
- `U† ∘L U = 1` gives `‖U x‖ = ‖x‖` by `(ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).2 hU`, and
  `ContinuousLinearMap.adjoint_inner_left` / `adjoint_inner_right` move `U†`.
- The inputs: `CftAnyons.le_bottomEnergy_of_form_ge_of_inner_eq_zero`, then `(CftAnyons.gap_form_iff_bottomEnergy …).1.2`.
- Completeness where it is not found by itself: `FiniteDimensional.completeSpace ℂ _` (the name `FiniteDimensional.complete` is deprecated).
  `lean/CftAnyons/Defs/ThermalDefect.lean`, line 20, has the local instance.
- <1>8: plain `induction k` on `∀ k, k ≤ L → ∀ x, …` with the constant `(1 + gstar) / ∏ i ∈ Finset.range k, (1 + ε i) - 1`. The type of
  `x : K k` changes only inside the statement, so no cast occurs, and `U k : K (k + 1) →L[ℂ] K k ⊗[ℂ] F k` fits `step` directly.
  Families `K : ℕ → Type*` with instance binders: `DominationTest.lean`, line 49, in the same folder.
- <1>7: `Finset.prod_range_succ`, `Finset.one_le_prod₀`, `Finset.prod_le_prod_of_subset_of_one_le₀`.
- <1>10, <1>11: `Real.mul_rpow`, `Real.rpow_neg`, `Real.rpow_pow_comm` (for $(\beta^k)^\delta=(\beta^\delta)^k$), `mul_neg_geom_sum`
  (for <1>11<2>1). `geom_sum_lt` does not apply to ℝ: it is stated for canonically ordered semifields.
