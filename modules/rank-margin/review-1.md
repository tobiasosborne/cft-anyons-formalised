# Review 1 of rank-margin
Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high). Date 2026-12-20.
Verdict: ACCEPT

Source read: `research/reconstruction/refinement-energy.md` §1 (inputs, PR95.1 with (3), (4), ⟨1⟩1, ⟨1⟩2
with ⟨2⟩2 and ⟨2⟩QED) and `research/reviews/reconstruction/refinement-energy.md` (paragraph "PR95.1 ⟨1⟩2 /
⟨2⟩1–2 and ⟨2⟩QED") in cft-anyons at HEAD `261c40b`. Both files are unchanged since `source_commit = 3f1acb2`.

## Findings

1. **minor**, interface of `split` and the notes (the dictionary). No typed output mentions eigenvalues: `split`
   does not say that `finrank P` is the number of eigenvalues of `D` below `v` in `S`. The typed outputs prove
   exactly this equivalence, for `D` self-adjoint and `S` invariant: (a) there is `P` with `finrank P ≤ b` and
   the form at least `v` on `S ∩ Pᗮ`, if and only if (b) every `Q ≤ S` on which the form is below `v` off zero
   has `finrank Q ≤ b`. `count` gives (a)⇒(b). `split` gives (b)⇒(a), because its `P` is such a `Q`. The step from
   (b) to the literal count "at most `b` eigenvalues below `v`" is only in the prose (`dim P` = number of
   `λ_i < v`). This is enough for the source's later use. In PR95.2 ⟨1⟩4, three orthonormal eigenvectors below
   `w'` span a `Q` of dimension 3, which contradicts (b) with `b = 2`. Repair: state in the notes that a consumer
   should phrase "at most `b` eigenvalues below `v` in `S`" as (b). If the literal count is wanted, add
   `finrank P = Fintype.card {i // λ i < v}` for the eigenvalues of the restriction as a separate output. This
   output can also be left out.
2. **minor**, scope (notes: "p = 1 suffices for §1"). That is true for §1. PR95.2 consumes (4) with `b = 2`
   under "In §1 assume (1) with p = 11", where `a_n = (1+ε_n)^{-1/11}`. The module therefore covers the source's
   use of (4) only when (1) also holds at `p = 1`. PR95.4 states (1) for `p = 1` or `11`, each with its own `ε_n`
   from (12), and `r` is then taken from the `p = 1` constants. Repair: record this in the notes or in
   `STRANDS.md`. A possible route that I have not checked against any source and that would need a blessed truth:
   for odd `p`, `B ≥ 0` gives `U†(1+B)^pU ≥ 0`, hence `1+D ≥ 0`. Hansen's inequality for the operator-monotone
   `t^{1/p}` and the isometry `U` then gives `U†(1+B)U ≤ (1+ε)^{1/p}(1+D)`. That is (1) at `p = 1` with the same
   `a_n`, so the p = 1 module would cover every odd `p`.
3. **nit**, `tensor` and `step`, `hω`. `‖ω‖ = 1` is not needed. Every hypothesis on `ω` (`hNω`, `hN1`, `hzS`,
   `hzP`, `hUS`) is homogeneous in `ω`. For `ω = 0`, `hN1` gives `N ≥ 1`, so the form is at least
   `c‖z‖² ≥ min(w,c)‖z‖²`. The hypothesis is harmless, matches `refinement-gap`, and the proof uses it for `J†J = 1`.
4. **nit**, ⟨1⟩3 ⟨2⟩2 and ⟨1⟩7. The orthonormal bases come from `\tref{mathlib-selfadjoint-eigenbasis}`
   applied to the zero operator on a subspace with the induced inner product. This is a legitimate use: the zero
   operator is self-adjoint and the subspace is a finite-dimensional complex inner product space. In Lean,
   `Submodule.orthogonal_orthogonal` and the orthogonal projection replace it.
5. **nit**, ⟨1⟩6 ⟨2⟩2–3. The proof writes `1 + w_* > 0`. The hypothesis is `0 ≤ w_*`, which gives `1 + w_* ≥ 1`.
   This is correct as written. Only `1 + w_* ≥ 0` is used, together with `0 ≤ c_k` (from `w_* ≤ c_k`, which
   `step` needs as `hc`).

No blocker, no major.

## Checked

**Statements, independently of the proof.**

- `compress`. Let `P = R.map U†`. Then `finrank P ≤ finrank R`, and for `x ⊥ P`, `y ∈ R`:
  `⟪y, Ux⟫ = ⟪U†y, x⟫ = 0` (order of arguments as in `hv`). Evaluating the Loewner inequality at `x` and using
  `‖Ux‖ = ‖x‖` gives `(1+v)‖x‖² ≤ (1+ε)(‖x‖² + re⟪x,Dx⟫)`. No self-adjointness of `D` or `B` is used. `hU` and
  `hε` (for `1+ε > 0`) are both needed. The statement holds for every sign of `v` and for `S = ⊥`, `R = ⊥`,
  `R = ⊤`.
- `tensor`. Let `z₀ = J†z`. Then `⟪η, z₀⟫ = ⟪η ⊗ ω, z⟫`, so `hzS` says exactly `z₀ ∈ S'ᗮᗮ = S'` (Mathlib's
  `mem_orthogonal` reads `∀ u ∈ K, ⟪u, v⟫ = 0`, the same order), and `hzP` says exactly
  `∀ y ∈ P', ⟪y, z₀⟫ = 0`, the antecedent of `hw`. The bound `w‖z₀‖² + c‖z₁‖² ≥ min(w,c)‖z‖²` holds for `w < 0`,
  `w > c`, `c = 0`, `P' = ⊥/⊤`, `S' = ⊥/⊤` and `dim F = 1`.
  - `hD'` is needed. Take `E = F = ℂ²`, `D' = diag(0,−1)`, `S' = span e₁`, `P' = ⊥`, `w = 0`, `c = 1/2`,
    `N = diag(0,1)`, `z = e₂ ⊗ f₂`. The form is `−1/2 < 0`.
  - `hc` is needed. With `c < w`, `c < 0` and `N` large on `ω⊥`, the form `c·⟪y,Ny⟫ < c`.
  - `hN` is needed. `N = [[0,a],[0,1]]` meets `hNω` and `hN1`, but `⟪f₁ − (a/2)f₂, N(·)⟫ = −a²/4`.
- `step`. The data are `R = P'.map J` with `J η = η ⊗ ω` and `finrank R ≤ finrank P'`. `hUS` covers `S'ᗮ`, and
  orthogonality to `R` covers `P'`. Then `tensor` at `z = Ux`, followed by `compress` with `v = min(w,c)`.
- Numerical check, 3000 random instances in `scratch/rank-margin/review/check.py`: `E` of dimension 1–4, `F` of
  dimension 1–3, random `S'`, `P'`, `S`, a random isometry `U` that satisfies `hUS`, and `D` built to meet the
  compression inequality, sometimes with slack. The least slack was `−2e−14` for `tensor` and `−6e−15` for
  `step`. Both bounds hold and are attained.
- `chain`. Let `A_k = ∏_{j<k}(1+ε_j)⁻¹ ∈ (0,1]`. `hr` multiplied by `A_L > 0` gives `r ≤ A_L ≤ A_k` for every
  real `r`, so negative `r` and `r = 0` are fine. The induction
  `min(1+w_k, 1+c_k) ≥ min(A_k(1+w_*), 1+w_*) = A_k(1+w_*)` uses `A_k ≤ 1` and `1+w_* ≥ 0`. The step
  `r(1+w_*) ≤ A_k(1+w_*)` uses `1+w_* ≥ 0`. `0 ≤ w_*` is also what gives `0 ≤ c_k` for `step`.
  - With `L = 0`, `r ≤ 1` and `r(1+w_*) − 1 ≤ w_* ≤ w`.
  - Only `k < L` data enter (`ε_j` for `j < k ≤ L`, `hD` for the predecessors only), so `D_L` needs nothing.
    `P₀ ≤ S 0` is never needed.
  - With `w_* = 0`, the bound becomes `r − 1`.
- `count`. If `x ∈ Q ∩ Pᗮ`, then `x ∈ S` and `x ⊥ P`, so the form is both `≥ v‖x‖²` and `< v‖x‖²` unless
  `x = 0`. Hence `Q ⊓ Pᗮ = ⊥` and `finrank Q ≤ finrank P`. This needs neither self-adjointness nor `P ≤ S`.
- `split`. Let `P` be the span of the eigenvectors of `D|_S` with `λ_i < v`. It is inside `S` and invariant.
  On `P \ 0` the form is `Σ λ_i|a_i|² < v Σ|a_i|²`, a strict inequality because some `a_i ≠ 0`. For `x ∈ S` with
  `x ⊥ P`, `a_i = ⟪v_i, x⟫ = 0` whenever `λ_i < v`. Eigenvalues equal to `v` fall on the `≥` side. With
  `S = ⊥`, `P = ⊥`.

**Against the source.**

- (4) with `w_* = min(w, γn_*)` (`≥ 0` since `w > 0` and `γ > 0`) and `c_k = γ n_{k+1} ≥ γ n_*` (fine sizes are
  nonbase). `r` with `r ∏(1+ε) ≤ 1` is the source's `r` at `p = 1`. With these, `chain` gives
  `w' = r(1 + min(w, γn_*)) − 1` and the same `b` at every size on each predecessor chain.
- `hD` (`D_k ≥ 0` on the whole joint space for `k < L`) is what the source has at that point. ⟨1⟩2 ⟨2⟩2 proves
  nonnegativity inductively under (3), and (4) sits inside PR95.1 under (3). It is needed on all of `K_k`
  because the positive-detail part carries all of `E`. This corresponds to `refinement-gap.chain`.
- `hUS` from "V preserves each puncture": `⟪η ⊗ ω, Uξ⟫ = ⟪Vη, ξ⟫`. This needs the joint space `K_m` to be the
  orthogonal sum of its punctures, so that `S'ᗮ` is the sum of the other punctures, and the punctures of `K_n` to
  be mutually orthogonal. Both hold for the PR1 joint space with all simple punctures once.
- The source's ⟨2⟩QED reads "the analysis image lies in predecessor-unit ⊗ 0 plus all positive detail". That is
  exactly the hypothesis of `tensor` on `z = Uξ`, and `compress` is its min–max replaced by a form argument.

**Steps.**

- ⟨1⟩1 is re-derived as above.
- ⟨1⟩2: `⟪Σxᵢ⊗fᵢ, (T⊗1)Σx'ᵢ⊗fᵢ⟫ = Σ⟪xᵢ, Tx'ᵢ⟫`. Correct.
- ⟨1⟩3:
  - `J†(x⊗y) = ⟪ω,y⟫x` and `JJ† = 1⊗p`, where `p = |ω⟩⟨ω|`.
  - The cross terms vanish without using self-adjointness of `D'`: `⟪Jz₀, Tz₁⟫ = ⟪z₀, D'J†z₁⟫ = 0`, since
    `J†T = D'J†`, and `⟪z₁, TJz₀⟫ = ⟪J†z₁, D'z₀⟫ = 0`.
  - `N ≥ 1 − p` uses `Nω = 0` and `⟪ω, Ny₁⟫ = ⟪Nω, y₁⟫ = 0`, so `hN` is used. `(1⊗N)Jz₀ = 0` with
    self-adjointness kills the cross terms of `1⊗N`, and `(1⊗(1−p))z₁ = z₁`.
- ⟨1⟩4–⟨1⟩6 are as above.
- ⟨1⟩7: `⟪pᵢ, x⟫ = 0` for an orthonormal basis of `P` gives `x ⊥ P`, by conjugate-linearity in the first slot.
- ⟨1⟩8: the restriction is symmetric in the induced inner product, and the expansion in its eigenbasis is
  correct.
- Every declared input is used, each as its database entry reads, and no other input is used. Every hypothesis
  of every output is used. Only `hω` is not needed for the truth of the statement (finding 3).

## For the Lean prover

All of these exist in `~/.cache/aipm-lean/packages-v4.36.0/mathlib` or under `lean/`.

- **Adjoints.** `ContinuousLinearMap.adjoint_inner_left/right` (`Analysis/InnerProductSpace/Adjoint.lean:120,124`).
- **Images.**
  - `Submodule.finrank_map_le` (`LinearAlgebra/Dimension/Constructions.lean:405`) gives `P = R.map (U† : _ →ₗ _)`
    in `compress` and `R = P'.map J` in `step`.
  - `J` can be `((TensorProduct.mk ℂ E F).flip ω).toContinuousLinearMap` (finite dimension), with `J†` its
    adjoint.
- **Tensor products.**
  - `TensorProduct.inner_tmul` (`Analysis/InnerProductSpace/TensorProduct.lean:69`).
  - `TensorProduct.ext_iff_inner_right/left` (`:179,184`).
  - `ContinuousLinearMap.rTensor_eq_mapL`, `lTensor_eq_mapL` (`:693,697`).
  - `TensorProduct.adjoint_mapL` (`:706`).
  - `TensorProduct.mapL_nonneg`, `mapL_sub_left/right`, `mapL_one_one` (`lean/CftAnyons/ForMathlib/TensorOperator.lean`).
- **A shorter route for `tensor`.** Follow `tensor_decomposition`/`tensor_gap` in
  `Results/Reconstruction/RefinementGap.lean:106–160`, with `p = rankOne ℂ ω ω` (`rankOne_apply`,
  `Analysis/InnerProductSpace/LinearMap.lean:325`).
  - Write `B = mapL D' p + mapL D' (1−p) + c • mapL 1 (N−(1−p)) + c • mapL 1 (1−p)`. The middle two terms are
    `≥ 0` by `mapL_nonneg`.
  - Check `mapL D' p = J ∘L D' ∘L J†` and `mapL 1 p = J ∘L J†` on `tmul`.
  - Then `re⟪z, Bz⟫ ≥ re⟪z₀, D'z₀⟫ + c(‖z‖² − ‖z₀‖²)`. This avoids the cross-term step ⟨1⟩3 ⟨2⟩3.
  - `one_sub_rankOne_nonneg` and `smul_one_sub_rankOne_le` (`RefinementGap.lean:56,60`) are `private`: move them
    to `ForMathlib` or copy them.
- **Membership in `S'`.** `Submodule.mem_orthogonal` (`Analysis/InnerProductSpace/Orthogonal.lean:52`) and
  `Submodule.orthogonal_orthogonal` (`Projection/Submodule.lean:59`) give `z₀ ∈ S'`.
- **`count`.** Show `Q ⊓ Pᗮ = ⊥`, then use `Submodule.finrank_add_finrank_le_of_disjoint`
  (`LinearAlgebra/FiniteDimensional/Lemmas.lean:66`) and `Submodule.finrank_add_finrank_orthogonal`
  (`Projection/FiniteDimensional.lean:110`). Alternatively use `LinearMap.finrank_le_finrank_of_injective`
  (`LinearAlgebra/Dimension/StrongRankCondition.lean:540`).
- **`split`.** Follow the pattern of `MassSeparation.lean:76–100`:
  - `hD.isSymmetric.restrict_invariant hS` (`Analysis/InnerProductSpace/Symmetric.lean:136`),
    `eigenvectorBasis`, `apply_eigenvectorBasis` (`Spectrum.lean:296,318`).
  - `OrthonormalBasis.sum_sq_norm_inner_right` (`PiL2.lean:499`).
  - `P = (span ℂ (v '' {i | λ i < v})).map S.subtype`.
- **Forms and `chain`.**
  - Extract the form inequality from `h` as `refinement_gap_step` does (`RefinementGap.lean:164–190`), with
    `re_inner_real_smul_apply` and `re_inner_real_smul_one_apply` (`ForMathlib/LoewnerForm.lean:56–70`).
  - The product bound in `chain` is the private `one_le_prod_and_mul_prod_le` (`RefinementGap.lean:196`).
