/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.LoewnerForm
public import CftAnyons.ForMathlib.TensorOperator
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# A bound on the number of low eigenvalues propagated along a refinement chain

Module `rank-margin`. A form bound "at least `w` on the vectors of `S` orthogonal to a subspace `P`"
says that at most `dim P` eigenvalues lie below `w` in `S`. A refinement inequality at the first
power, `U† (1 + D' ⊗ 1 + c 1 ⊗ N) U ≤ (1 + ε) (1 + D)`, carries such a bound from `D'` to `D` with
the same dimension and the loss `1 + ε`, provided `U` maps the sector `S` into `S' ⊗ ω` plus all
positive detail.

## Main results

* `CftAnyons.exists_submodule_form_ge_of_compression_le`: a form bound through a compression.
* `CftAnyons.tensor_form_ge_of_orthogonal`: the form of `D' ⊗ 1 + c 1 ⊗ N` off `P' ⊗ ω`.
* `CftAnyons.refinement_rank_step`: one refinement step.
* `CftAnyons.refinement_rank_chain`: a uniform bound along a chain.
* `CftAnyons.finrank_le_of_form_lt_of_form_ge`,
  `CftAnyons.exists_submodule_form_lt_and_form_ge`: the dictionary with eigenvalue counts.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace TensorProduct
open InnerProductSpace (rankOne)

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

section Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The projection onto the complement of a unit vector is positive. -/
private theorem one_sub_rankOne_nonneg' {u : F} (hu : ‖u‖ = 1) : 0 ≤ 1 - rankOne ℂ u u :=
  (InnerProductSpace.isStarProjection_rankOne_self hu).one_sub.nonneg

/-- A form bound `‖y‖² ≤ re ⟪y, N y⟫` on the complement of a unit zero vector is the operator
inequality `1 - |u⟩⟨u| ≤ N`. -/
private theorem one_sub_rankOne_le {N : F →L[ℂ] F} (hN : IsSelfAdjoint N) {u : F}
    (hu : ‖u‖ = 1) (hNu : N u = 0)
    (hN1 : ∀ y, ⟪u, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N y⟫_ℂ) :
    1 - rankOne ℂ u u ≤ N := by
  refine ContinuousLinearMap.le_of_re_inner_le
    (IsSelfAdjoint.of_nonneg (one_sub_rankOne_nonneg' hu)) hN fun x ↦ ?_
  set y := (1 - rankOne ℂ u u) x with hy
  have hy' : y = x - ⟪u, x⟫_ℂ • u := rfl
  have huy : ⟪u, y⟫_ℂ = 0 := by
    rw [hy', inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp
  have hNy : N y = N x := by rw [hy', map_sub, map_smul, hNu, smul_zero, sub_zero]
  have huN : ⟪u, N x⟫_ℂ = 0 := by
    have : ⟪N u, x⟫_ℂ = ⟪u, N x⟫_ℂ := hN.isSymmetric u x
    rw [← this, hNu, inner_zero_left]
  have hxN : ⟪y, N y⟫_ℂ = ⟪x, N x⟫_ℂ := by
    rw [hNy, hy', inner_sub_left, inner_smul_left, huN, mul_zero, sub_zero]
  have hxy : ⟪x, y⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [hy', inner_sub_left x, inner_smul_left, ← hy', huy, mul_zero, sub_zero]
  rw [hxy, inner_self_eq_norm_sq, ← hxN]
  exact hN1 y huy

/-- The adjoint of `η ↦ η ⊗ ω` on a simple tensor. -/
private theorem adjoint_tmul_apply {ω : F} {J : E →L[ℂ] E ⊗[ℂ] F} (hJ : ∀ η, J η = η ⊗ₜ[ℂ] ω)
    (x : E) (y : F) : (J†) (x ⊗ₜ[ℂ] y) = ⟪ω, y⟫_ℂ • x := by
  refine ext_inner_left ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, hJ, TensorProduct.inner_tmul, inner_smul_right,
    mul_comm]

/-- `T ⊗ |ω⟩⟨ω|` is `J T J†` for `J η = η ⊗ ω`. -/
private theorem mapL_rankOne {ω : F} {J : E →L[ℂ] E ⊗[ℂ] F} (hJ : ∀ η, J η = η ⊗ₜ[ℂ] ω)
    (T : E →L[ℂ] E) : TensorProduct.mapL T (rankOne ℂ ω ω) = J ∘L T ∘L J† := by
  apply ContinuousLinearMap.coe_inj.mp
  ext x y
  simp [adjoint_tmul_apply hJ, hJ, InnerProductSpace.rankOne_apply, TensorProduct.smul_tmul']

/-- The operator `D' ⊗ 1 + c 1 ⊗ N` split along `ω`. -/
private theorem tensor_split (D' : E →L[ℂ] E) (N p : F →L[ℂ] F) (c : ℝ) :
    D'.rTensor F + c • N.lTensor E =
      TensorProduct.mapL D' p + TensorProduct.mapL D' (1 - p) +
        c • TensorProduct.mapL 1 (N - (1 - p)) + c • TensorProduct.mapL 1 (1 - p) := by
  simp only [← Complex.coe_smul, TensorProduct.mapL_sub_right, TensorProduct.mapL_one_one,
    ContinuousLinearMap.rTensor_eq_mapL, ContinuousLinearMap.lTensor_eq_mapL]
  simp only [← ContinuousLinearMap.one_def]
  module

/-- A vector `z` of `E ⊗ F` whose zero-detail part, given by `⟪η, z₀⟫ = ⟪η ⊗ ω, z⟫`, lies in `S'`
and is orthogonal to `P'` has `min w c ‖z‖² ≤ re ⟪z, (D' ⊗ 1 + c 1 ⊗ N) z⟫`.
`module: rank-margin.tensor` -/
theorem tensor_form_ge_of_orthogonal (D' : E →L[ℂ] E) (hD' : 0 ≤ D') (N : F →L[ℂ] F)
    (hN : IsSelfAdjoint N) (ω : F) (hω : ‖ω‖ = 1) (hNω : N ω = 0)
    (hN1 : ∀ y, ⟪ω, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N y⟫_ℂ) (c : ℝ) (hc : 0 ≤ c)
    (S' P' : Submodule ℂ E) (w : ℝ)
    (hw : ∀ x ∈ S', (∀ y ∈ P', ⟪y, x⟫_ℂ = 0) → w * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D' x⟫_ℂ)
    (z : E ⊗[ℂ] F) (hzS : ∀ η ∈ S'ᗮ, ⟪η ⊗ₜ[ℂ] ω, z⟫_ℂ = 0)
    (hzP : ∀ η ∈ P', ⟪η ⊗ₜ[ℂ] ω, z⟫_ℂ = 0) :
    min w c * ‖z‖ ^ 2 ≤ RCLike.re ⟪z, (D'.rTensor F + c • N.lTensor E) z⟫_ℂ := by
  obtain ⟨J, hJ⟩ : ∃ J : E →L[ℂ] E ⊗[ℂ] F, ∀ η, J η = η ⊗ₜ[ℂ] ω :=
    ⟨LinearMap.toContinuousLinearMap ((TensorProduct.mk ℂ E F).flip ω), fun _ ↦ rfl⟩
  set z₀ := (J†) z with hz₀
  have hinner : ∀ η, ⟪η, z₀⟫_ℂ = ⟪η ⊗ₜ[ℂ] ω, z⟫_ℂ := fun η ↦ by
    rw [hz₀, ContinuousLinearMap.adjoint_inner_right, hJ]
  have hz₀S : z₀ ∈ S' := by
    rw [← Submodule.orthogonal_orthogonal S', Submodule.mem_orthogonal]
    exact fun η hη ↦ (hinner η).trans (hzS η hη)
  have hD'z₀ := hw z₀ hz₀S fun η hη ↦ (hinner η).trans (hzP η hη)
  set p := rankOne ℂ ω ω
  have hp := one_sub_rankOne_nonneg' hω
  have hM : 0 ≤ N - (1 - p) := sub_nonneg.2 (one_sub_rankOne_le hN hω hNω hN1)
  have form : ∀ X : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F, 0 ≤ X → 0 ≤ RCLike.re ⟪z, X z⟫_ℂ :=
    fun X hX ↦ (ContinuousLinearMap.nonneg_iff_isPositive.1 hX).re_inner_nonneg_right z
  have h1 : RCLike.re ⟪z, TensorProduct.mapL D' p z⟫_ℂ = RCLike.re ⟪z₀, D' z₀⟫_ℂ := by
    rw [mapL_rankOne hJ, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply]
  have h2 := form _ (TensorProduct.mapL_nonneg hD' hp)
  have h3 := form _ (TensorProduct.mapL_nonneg (zero_le_one' (E →L[ℂ] E)) hM)
  have h4 : RCLike.re ⟪z, TensorProduct.mapL 1 (1 - p) z⟫_ℂ = ‖z‖ ^ 2 - ‖z₀‖ ^ 2 := by
    rw [TensorProduct.mapL_sub_right, TensorProduct.mapL_one_one, mapL_rankOne hJ,
      sub_apply, inner_sub_right, map_sub, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply, one_apply_eq_self, inner_self_eq_norm_sq,
      inner_self_eq_norm_sq]
  have h5 := form _ (TensorProduct.mapL_nonneg (zero_le_one' (E →L[ℂ] E)) hp)
  rw [h4] at h5
  rw [tensor_split D' N p c]
  simp only [add_apply, inner_add_right, map_add,
    ContinuousLinearMap.re_inner_real_smul_apply, h1, h4]
  have hm1 : min w c * ‖z₀‖ ^ 2 ≤ w * ‖z₀‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left w c) (sq_nonneg _)
  have hm2 : min w c * (‖z‖ ^ 2 - ‖z₀‖ ^ 2) ≤ c * (‖z‖ ^ 2 - ‖z₀‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (min_le_right w c) h5
  nlinarith [mul_nonneg hc h3]

end Single

section Compress

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- If the form of `B` is at least `v` on the vectors `U x`, `x ∈ S`, orthogonal to `R`, then the
form of `D` is at least `(1 + ε)⁻¹ (1 + v) - 1` on the vectors of `S` orthogonal to `U† R`.
`module: rank-margin.compress` -/
theorem exists_submodule_form_ge_of_compression_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (D : K →L[ℂ] K) (B : H →L[ℂ] H)
    (U : K →L[ℂ] H) (hU : U† ∘L U = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : U† ∘L (1 + B) ∘L U ≤ (1 + ε) • (1 + D)) (S : Submodule ℂ K) (R : Submodule ℂ H) (v : ℝ)
    (hv : ∀ x ∈ S, (∀ y ∈ R, ⟪y, U x⟫_ℂ = 0) → v * ‖x‖ ^ 2 ≤ RCLike.re ⟪U x, B (U x)⟫_ℂ) :
    ∃ P : Submodule ℂ K, Module.finrank ℂ P ≤ Module.finrank ℂ R ∧
      ∀ x ∈ S, (∀ y ∈ P, ⟪y, x⟫_ℂ = 0) →
        ((1 + ε)⁻¹ * (1 + v) - 1) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ := by
  refine ⟨R.map ((U†) : H →ₗ[ℂ] K), Submodule.finrank_map_le _ _, fun x hx hxP ↦ ?_⟩
  have h1 := hv x hx fun y hy ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hxP _ (Submodule.mem_map_of_mem hy)
  have hε1 : 0 < 1 + ε := by positivity
  have h2 := (ContinuousLinearMap.le_def.1 h).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, map_sub,
    ContinuousLinearMap.re_inner_real_smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
    add_apply, add_apply,
    one_apply_eq_self, one_apply_eq_self, inner_add_right,
    inner_add_right, map_add, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2
  rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).2 hU] at h2
  have h3 : (1 + ε)⁻¹ * ((1 + v) * ‖x‖ ^ 2) ≤ ‖x‖ ^ 2 + RCLike.re ⟪x, D x⟫_ℂ :=
    (inv_mul_le_iff₀ hε1).2 (by linarith)
  linarith

/-- A subspace of `S` on which the form of `D` is below `v` off zero has dimension at most that of
any `P` such that the form is at least `v` on the vectors of `S` orthogonal to `P`.
`module: rank-margin.count` -/
theorem finrank_le_of_form_lt_of_form_ge (D : K →L[ℂ] K) (S P Q : Submodule ℂ K) (v : ℝ)
    (hP : ∀ x ∈ S, (∀ y ∈ P, ⟪y, x⟫_ℂ = 0) → v * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ) (hQS : Q ≤ S)
    (hQ : ∀ x ∈ Q, x ≠ 0 → RCLike.re ⟪x, D x⟫_ℂ < v * ‖x‖ ^ 2) :
    Module.finrank ℂ Q ≤ Module.finrank ℂ P := by
  have hdisj : Disjoint Q Pᗮ := by
    rw [Submodule.disjoint_def]
    intro x hxQ hxP
    by_contra hx
    have h1 := hP x (hQS hxQ) fun y hy ↦ Submodule.inner_right_of_mem_orthogonal hy hxP
    have h2 := hQ x hxQ hx
    linarith
  have := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  have := P.finrank_add_finrank_orthogonal
  omega

/-- For a self-adjoint `D` and an invariant `S`, the span of the eigenvectors in `S` with
eigenvalue below `v` carries a form below `v` off zero, and the form is at least `v` on the
vectors of `S` orthogonal to it. `module: rank-margin.split` -/
theorem exists_submodule_form_lt_and_form_ge (D : K →L[ℂ] K) (hD : IsSelfAdjoint D)
    (S : Submodule ℂ K) (hS : ∀ x ∈ S, D x ∈ S) (v : ℝ) :
    ∃ P : Submodule ℂ K, P ≤ S ∧ (∀ x ∈ P, D x ∈ P) ∧
      (∀ x ∈ P, x ≠ 0 → RCLike.re ⟪x, D x⟫_ℂ < v * ‖x‖ ^ 2) ∧
      ∀ x ∈ S, (∀ y ∈ P, ⟪y, x⟫_ℂ = 0) → v * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ := by
  let T : S →ₗ[ℂ] S := (D : K →ₗ[ℂ] K).restrict hS
  have hT : T.IsSymmetric := hD.isSymmetric.restrict_invariant hS
  set b := hT.eigenvectorBasis rfl
  set lam := hT.eigenvalues rfl
  have hTb (i) : D (b i) = (lam i : ℂ) • (b i : K) :=
    congrArg Subtype.val (hT.apply_eigenvectorBasis rfl i)
  have hform (z : S) : RCLike.re ⟪(z : K), D z⟫_ℂ - v * ‖(z : K)‖ ^ 2 =
      ∑ i, (lam i - v) * ‖⟪b i, z⟫_ℂ‖ ^ 2 := by
    have h1 : ⟪z, T z⟫_ℂ = ∑ i, ((lam i * ‖⟪b i, z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← b.sum_inner_mul_inner z (T z)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hT (b i) z, hT.apply_eigenvectorBasis, inner_smul_left, ← inner_conj_symm z (b i)]
      simp only [RCLike.conj_ofReal]
      rw [mul_left_comm, RCLike.conj_mul]
      push_cast
      rfl
    have h2 := b.sum_sq_norm_inner_right z
    change RCLike.re ⟪z, T z⟫_ℂ - v * ‖z‖ ^ 2 = _
    rw [h1, ← h2, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  let P := Submodule.span ℂ ((fun i ↦ (b i : K)) '' {i | lam i < v})
  have hPS : P ≤ S := Submodule.span_le.2 (Set.image_subset_iff.2 fun i _ ↦ (b i).2)
  have hbP (i) (hi : lam i < v) : (b i : K) ∈ P := Submodule.subset_span ⟨i, hi, rfl⟩
  have hbP' (i) (hi : ¬ lam i < v) : ∀ x ∈ P, ⟪(b i : K), x⟫_ℂ = 0 := by
    intro x hx
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_right]
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun j hj ↦ ?_) hx
    rw [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    exact b.orthonormal.2 hij
  refine ⟨P, hPS, fun x hx ↦ ?_, fun x hx hx0 ↦ ?_, fun x hx hxP ↦ ?_⟩
  · refine (Submodule.span_le (p := P.comap (D : K →ₗ[ℂ] K))).2
      (Set.image_subset_iff.2 fun i hi ↦ ?_) hx
    rw [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, hTb]
    exact P.smul_mem _ (hbP i hi)
  · have h := hform ⟨x, hPS hx⟩
    simp only at h
    suffices hs : ∑ i, (lam i - v) * ‖⟪b i, (⟨x, hPS hx⟩ : S)⟫_ℂ‖ ^ 2 < 0 by linarith
    have hzero (i) (hi : ¬ lam i < v) : ⟪b i, (⟨x, hPS hx⟩ : S)⟫_ℂ = 0 := hbP' i hi x hx
    obtain ⟨j, hj⟩ : ∃ j, ⟪b j, (⟨x, hPS hx⟩ : S)⟫_ℂ ≠ 0 := by
      by_contra hall
      push Not at hall
      have := b.sum_sq_norm_inner_right ⟨x, hPS hx⟩
      simp only [hall, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero] at this
      exact hx0 (by simpa using this.symm)
    have hjv : lam j < v := by
      by_contra hjv
      exact hj (hzero j hjv)
    refine Finset.sum_neg' (fun i _ ↦ ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · by_cases hi : lam i < v
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      · rw [hzero i hi, norm_zero]
        simp
    · exact mul_neg_of_neg_of_pos (by linarith) (pow_pos (norm_pos_iff.2 hj) 2)
  · have h := hform ⟨x, hx⟩
    simp only at h
    suffices hs : 0 ≤ ∑ i, (lam i - v) * ‖⟪b i, (⟨x, hx⟩ : S)⟫_ℂ‖ ^ 2 by linarith
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hi : lam i < v
    · have : ⟪b i, (⟨x, hx⟩ : S)⟫_ℂ = 0 := hxP _ (hbP i hi)
      rw [this, norm_zero]
      simp
    · exact mul_nonneg (by linarith) (sq_nonneg _)

end Compress

section Step

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- One refinement step: the inequality `U† (1 + D' ⊗ 1 + c 1 ⊗ N) U ≤ (1 + ε) (1 + D)` carries a
form bound off a subspace `P'` from `D'` to `D`, off a subspace of no larger dimension.
`module: rank-margin.step` -/
theorem refinement_rank_step (D' : E →L[ℂ] E) (hD' : 0 ≤ D') (N : F →L[ℂ] F)
    (hN : IsSelfAdjoint N) (ω : F) (hω : ‖ω‖ = 1) (hNω : N ω = 0)
    (hN1 : ∀ y, ⟪ω, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N y⟫_ℂ) (c : ℝ) (hc : 0 ≤ c)
    (S' P' : Submodule ℂ E) (w : ℝ)
    (hw : ∀ x ∈ S', (∀ y ∈ P', ⟪y, x⟫_ℂ = 0) → w * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D' x⟫_ℂ)
    (D : K →L[ℂ] K) (U : K →L[ℂ] E ⊗[ℂ] F) (hU : U† ∘L U = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : U† ∘L (1 + (D'.rTensor F + c • N.lTensor E)) ∘L U ≤ (1 + ε) • (1 + D))
    (S : Submodule ℂ K) (hUS : ∀ ξ ∈ S, ∀ η ∈ S'ᗮ, ⟪η ⊗ₜ[ℂ] ω, U ξ⟫_ℂ = 0) :
    ∃ P : Submodule ℂ K, Module.finrank ℂ P ≤ Module.finrank ℂ P' ∧
      ∀ x ∈ S, (∀ y ∈ P, ⟪y, x⟫_ℂ = 0) →
        ((1 + ε)⁻¹ * (1 + min w c) - 1) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ := by
  set R := P'.map ((TensorProduct.mk ℂ E F).flip ω)
  obtain ⟨P, hPR, hP⟩ := exists_submodule_form_ge_of_compression_le D _ U hU ε hε h S R
    (min w c) fun x hx hxR ↦ by
      have h1 := tensor_form_ge_of_orthogonal D' hD' N hN ω hω hNω hN1 c hc S' P' w hw (U x)
        (hUS x hx) fun η hη ↦ hxR _ (Submodule.mem_map_of_mem hη)
      rwa [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).2 hU] at h1
  exact ⟨P, hPR.trans (Submodule.finrank_map_le _ _), hP⟩

end Step

/-- The partial products of the losses are at least `1`, and `r` times them is at most `1`. -/
private theorem one_le_prod_and_mul_prod_le' {L : ℕ} {ε : ℕ → ℝ} {r : ℝ}
    (hε : ∀ k < L, 0 ≤ ε k) (hr : r * ∏ k ∈ Finset.range L, (1 + ε k) ≤ 1) {k : ℕ} (hk : k ≤ L) :
    1 ≤ ∏ i ∈ Finset.range k, (1 + ε i) ∧ r * ∏ i ∈ Finset.range k, (1 + ε i) ≤ 1 := by
  have h1 : ∀ i < L, 1 ≤ 1 + ε i := fun i hi ↦ le_add_of_nonneg_right (hε i hi)
  have hk1 : 1 ≤ ∏ i ∈ Finset.range k, (1 + ε i) :=
    Finset.one_le_prod₀ fun i hi ↦ h1 i ((Finset.mem_range.1 hi).trans_le hk)
  refine ⟨hk1, ?_⟩
  rcases le_or_gt 0 r with hr0 | hr0
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hr0) hr
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_subset_range.2 hk)
      (fun i hi ↦ zero_le_one.trans (h1 i ((Finset.mem_range.1 hi).trans_le hk)))
      fun i hi _ ↦ h1 i (Finset.mem_range.1 hi)
  · nlinarith

/-- Along a chain of refinement steps a form bound off a subspace of dimension at most `dim P₀`
persists with constant `r (1 + wstar) - 1`, where `r` controls the product of the losses.
`module: rank-margin.chain` -/
theorem refinement_rank_chain (L : ℕ) (K F : ℕ → Type*)
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)]
    [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)]
    [∀ k, FiniteDimensional ℂ (F k)]
    (D : ∀ k, K k →L[ℂ] K k) (N : ∀ k, F k →L[ℂ] F k) (ω : ∀ k, F k)
    (U : ∀ k, K (k + 1) →L[ℂ] K k ⊗[ℂ] F k) (c ε : ℕ → ℝ) (S : ∀ k, Submodule ℂ (K k))
    (P₀ : Submodule ℂ (K 0)) (w wstar r : ℝ) (hD : ∀ k < L, 0 ≤ D k)
    (hN : ∀ k < L, IsSelfAdjoint (N k)) (hω : ∀ k < L, ‖ω k‖ = 1)
    (hNω : ∀ k < L, N k (ω k) = 0)
    (hN1 : ∀ k < L, ∀ y, ⟪ω k, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N k y⟫_ℂ)
    (hU : ∀ k < L, (U k)† ∘L U k = 1) (hε : ∀ k < L, 0 ≤ ε k)
    (hstep : ∀ k < L, (U k)† ∘L (1 + ((D k).rTensor (F k) + c k • (N k).lTensor (K k))) ∘L U k ≤
      (1 + ε k) • (1 + D (k + 1)))
    (hUS : ∀ k < L, ∀ ξ ∈ S (k + 1), ∀ η ∈ (S k)ᗮ, ⟪η ⊗ₜ[ℂ] ω k, U k ξ⟫_ℂ = 0)
    (hbase : ∀ x ∈ S 0, (∀ y ∈ P₀, ⟪y, x⟫_ℂ = 0) → w * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D 0 x⟫_ℂ)
    (hwstar : 0 ≤ wstar) (hw : wstar ≤ w) (hc : ∀ k < L, wstar ≤ c k)
    (hr : r * ∏ k ∈ Finset.range L, (1 + ε k) ≤ 1) :
    ∀ k ≤ L, ∃ P : Submodule ℂ (K k), Module.finrank ℂ P ≤ Module.finrank ℂ P₀ ∧
      ∀ x ∈ S k, (∀ y ∈ P, ⟪y, x⟫_ℂ = 0) →
        (r * (1 + wstar) - 1) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D k x⟫_ℂ := by
  have hm := fun k hk ↦ one_le_prod_and_mul_prod_le' hε hr (k := k) hk
  have hgs : 0 ≤ 1 + wstar := by linarith
  have hsharp : ∀ k, k ≤ L → ∃ P : Submodule ℂ (K k),
      Module.finrank ℂ P ≤ Module.finrank ℂ P₀ ∧ ∀ x ∈ S k, (∀ y ∈ P, ⟪y, x⟫_ℂ = 0) →
        ((1 + wstar) / ∏ i ∈ Finset.range k, (1 + ε i) - 1) * ‖x‖ ^ 2 ≤
          RCLike.re ⟪x, D k x⟫_ℂ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨P₀, le_rfl, fun x hx hxP ↦ le_trans ?_ (hbase x hx hxP)⟩
      exact mul_le_mul_of_nonneg_right (by simpa using hw) (sq_nonneg _)
    | succ k ih =>
      intro hk
      have hkL : k < L := hk
      obtain ⟨P, hPdim, hP⟩ := ih hkL.le
      have hγc : (1 + wstar) / ∏ i ∈ Finset.range k, (1 + ε i) - 1 ≤ c k := by
        linarith [div_le_self hgs (hm k hkL.le).1, hc k hkL]
      obtain ⟨P', hP'dim, hP'⟩ := refinement_rank_step (D k) (hD k hkL) (N k) (hN k hkL) (ω k)
        (hω k hkL) (hNω k hkL) (hN1 k hkL) (c k) (hwstar.trans (hc k hkL)) (S k) P _ hP
        (D (k + 1)) (U k) (hU k hkL) (ε k) (hε k hkL) (hstep k hkL) (S (k + 1)) (hUS k hkL)
      refine ⟨P', hP'dim.trans hPdim, fun x hx hxP ↦ ?_⟩
      have h := hP' x hx hxP
      rw [min_eq_left hγc, add_sub_cancel, ← div_eq_inv_mul, div_div,
        ← Finset.prod_range_succ] at h
      exact h
  intro k hk
  obtain ⟨P, hPdim, hP⟩ := hsharp k hk
  refine ⟨P, hPdim, fun x hx hxP ↦ le_trans ?_ (hP x hx hxP)⟩
  refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ 1) (sq_nonneg _)
  rw [le_div_iff₀ (one_pos.trans_le (hm k hk).1)]
  nlinarith [mul_le_mul_of_nonneg_right (hm k hk).2 hgs]

end CftAnyons
