/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.LoewnerForm
public import CftAnyons.ForMathlib.TensorOperator
public import CftAnyons.Results.Reconstruction.EigenvalueCompression

/-!
# A gap propagated along a refinement chain

Module `refinement-gap`. A self-adjoint operator with a unit zero vector has gap `g` when its form
is at least `g ‖x‖²` on the orthogonal complement of that vector. A refinement inequality at the
first power, `U† (1 + D' ⊗ 1 + c 1 ⊗ N) U ≤ (1 + ε) (1 + D)`, carries the gap from `D'` to `D`
with the loss `1 + ε`. Along a chain the losses multiply, and they stay bounded when the sizes grow
geometrically and `ε` decays like a power of the size.

## Main results

* `CftAnyons.nonneg_and_ker_eq_span_of_form_ge`: a positive gap makes the zero simple and the
  operator positive.
* `CftAnyons.tensor_gap`: the gap of `D ⊗ 1 + c 1 ⊗ N` is at least `min g c`.
* `CftAnyons.refinement_gap_step`: one refinement step.
* `CftAnyons.refinement_gap_chain`: a uniform gap along a chain.
* `CftAnyons.refinement_product_bound`: the product of the losses for geometrically growing sizes.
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
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

omit [FiniteDimensional ℂ K] in
/-- The form of the projection onto the complement of a vector. -/
private theorem re_inner_one_sub_rankOne (u x : K) :
    RCLike.re ⟪x, (1 - rankOne ℂ u u) x⟫_ℂ = ‖x‖ ^ 2 - ‖⟪u, x⟫_ℂ‖ ^ 2 := by
  rw [sub_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply, inner_sub_right,
    inner_smul_right, map_sub, inner_mul_symm_re_eq_norm, inner_self_eq_norm_sq, norm_mul,
    norm_inner_symm x u, sq ‖⟪u, x⟫_ℂ‖]

/-- The projection onto the complement of a unit vector is positive. -/
private theorem one_sub_rankOne_nonneg {u : K} (hu : ‖u‖ = 1) : 0 ≤ 1 - rankOne ℂ u u :=
  (InnerProductSpace.isStarProjection_rankOne_self hu).one_sub.nonneg

/-- A form bound on the complement of a unit zero vector is an operator inequality. -/
private theorem smul_one_sub_rankOne_le {T : K →L[ℂ] K} (hT : IsSelfAdjoint T) {u : K}
    (hu : ‖u‖ = 1) (hTu : T u = 0) {h : ℝ}
    (hgap : ∀ x, ⟪u, x⟫_ℂ = 0 → h * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) :
    h • (1 - rankOne ℂ u u) ≤ T := by
  refine ContinuousLinearMap.le_of_re_inner_le (ContinuousLinearMap.isSelfAdjoint_real_smul h
    (.of_nonneg (one_sub_rankOne_nonneg hu))) hT fun x ↦ ?_
  rw [ContinuousLinearMap.re_inner_real_smul_apply]
  set y := (1 - rankOne ℂ u u) x with hy
  have hy' : y = x - ⟪u, x⟫_ℂ • u := rfl
  have huy : ⟪u, y⟫_ℂ = 0 := by
    rw [hy', inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp
  have hTy : T y = T x := by rw [hy', map_sub, map_smul, hTu, smul_zero, sub_zero]
  have huT : ⟪u, T x⟫_ℂ = 0 := by
    have : ⟪T u, x⟫_ℂ = ⟪u, T x⟫_ℂ := hT.isSymmetric u x
    rw [← this, hTu, inner_zero_left]
  have hxT : ⟪y, T y⟫_ℂ = ⟪x, T x⟫_ℂ := by
    rw [hTy, hy', inner_sub_left, inner_smul_left, huT, mul_zero, sub_zero]
  have hxy : ⟪x, y⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [hy', inner_sub_left x, inner_smul_left, ← hy', huy, mul_zero, sub_zero]
  rw [hxy, inner_self_eq_norm_sq, ← hxT]
  exact hgap y huy

/-- A self-adjoint operator with a unit zero vector and a positive gap above it is positive, and its
kernel is the line of that vector. `module: refinement-gap.simple` -/
theorem nonneg_and_ker_eq_span_of_form_ge (D : K →L[ℂ] K) (hD : IsSelfAdjoint D) (Ω : K)
    (hΩ : ‖Ω‖ = 1) (hDΩ : D Ω = 0) (h : ℝ) (hh : 0 < h)
    (hgap : ∀ x, ⟪Ω, x⟫_ℂ = 0 → h * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ) :
    0 ≤ D ∧ LinearMap.ker (D : K →ₗ[ℂ] K) = Submodule.span ℂ {Ω} := by
  have hle := smul_one_sub_rankOne_le hD hΩ hDΩ hgap
  refine ⟨(smul_nonneg hh.le (one_sub_rankOne_nonneg hΩ)).trans hle, le_antisymm (fun x hx ↦ ?_) ?_⟩
  · have hDx : D x = 0 := hx
    set y := x - ⟪Ω, x⟫_ℂ • Ω with hy
    have hΩy : ⟪Ω, y⟫_ℂ = 0 := by
      rw [hy, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
      simp
    have hDy : D y = 0 := by rw [hy, map_sub, map_smul, hDΩ, hDx, smul_zero, sub_zero]
    have h1 := hgap y hΩy
    rw [hDy, inner_zero_right, map_zero] at h1
    have h2 : ‖y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hh
    have hy0 : y = 0 := by simpa using le_antisymm h2 (sq_nonneg _)
    rw [sub_eq_zero.1 (hy.symm.trans hy0)]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Ω)
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 hDΩ

/-- The positive terms of the comparison operator above the complement of the product vector. -/
private theorem tensor_decomposition (D P : E →L[ℂ] E) (N p : F →L[ℂ] F) (g c μ : ℝ) :
    D.rTensor F + c • N.lTensor E - μ • (1 - TensorProduct.mapL P p) =
      TensorProduct.mapL (D - g • (1 - P)) 1 + c • TensorProduct.mapL 1 (N - (1 - p)) +
        (g - μ) • TensorProduct.mapL (1 - P) 1 + (c - μ) • TensorProduct.mapL 1 (1 - p) +
        μ • TensorProduct.mapL (1 - P) (1 - p) := by
  simp only [← Complex.coe_smul, TensorProduct.mapL_sub_left, TensorProduct.mapL_sub_right,
    TensorProduct.mapL_smul_left, TensorProduct.mapL_one_one,
    ContinuousLinearMap.rTensor_eq_mapL, ContinuousLinearMap.lTensor_eq_mapL]
  push_cast
  simp only [← ContinuousLinearMap.one_def]
  module

/-- The operator `D ⊗ 1 + c 1 ⊗ N` kills the product of the zero vectors, and its form is at least
`min g c` on the complement of that product. `module: refinement-gap.tensor` -/
theorem tensor_gap (D : E →L[ℂ] E) (hD : IsSelfAdjoint D) (Ω : E) (hΩ : ‖Ω‖ = 1) (hDΩ : D Ω = 0)
    (g : ℝ) (hg : 0 ≤ g) (hgap : ∀ x, ⟪Ω, x⟫_ℂ = 0 → g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ)
    (N : F →L[ℂ] F) (hN : IsSelfAdjoint N) (ω : F) (hω : ‖ω‖ = 1) (hNω : N ω = 0)
    (hN1 : ∀ y, ⟪ω, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N y⟫_ℂ) (c : ℝ) (hc : 0 ≤ c) :
    (D.rTensor F + c • N.lTensor E) (Ω ⊗ₜ[ℂ] ω) = 0 ∧
      ∀ z : E ⊗[ℂ] F, ⟪Ω ⊗ₜ[ℂ] ω, z⟫_ℂ = 0 →
        min g c * ‖z‖ ^ 2 ≤ RCLike.re ⟪z, (D.rTensor F + c • N.lTensor E) z⟫_ℂ := by
  constructor
  · rw [← Complex.coe_smul, add_apply, smul_apply, ContinuousLinearMap.rTensor_tmul,
      ContinuousLinearMap.lTensor_tmul, hDΩ, hNω, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      smul_zero, add_zero]
  intro z hz
  have hA : 0 ≤ D - g • (1 - rankOne ℂ Ω Ω) :=
    sub_nonneg.2 (smul_one_sub_rankOne_le hD hΩ hDΩ hgap)
  have hM : 0 ≤ N - (1 - rankOne ℂ ω ω) := by
    have := smul_one_sub_rankOne_le hN hω hNω (h := 1) (by simpa using hN1)
    rwa [one_smul, ← sub_nonneg] at this
  have hP := one_sub_rankOne_nonneg hΩ
  have hp := one_sub_rankOne_nonneg hω
  have hq : TensorProduct.mapL (rankOne ℂ Ω Ω) (rankOne ℂ ω ω) =
      rankOne ℂ (Ω ⊗ₜ[ℂ] ω) (Ω ⊗ₜ[ℂ] ω) := by
    apply ContinuousLinearMap.coe_inj.mp
    ext x y
    simp [TensorProduct.smul_tmul', smul_smul, mul_comm]
  have hpos : 0 ≤ D.rTensor F + c • N.lTensor E -
      min g c • (1 - rankOne ℂ (Ω ⊗ₜ[ℂ] ω) (Ω ⊗ₜ[ℂ] ω)) := by
    rw [← hq, tensor_decomposition D _ N _ g c]
    have := sub_nonneg.2 (min_le_left g c)
    have := sub_nonneg.2 (min_le_right g c)
    have := le_min hg hc
    have h1 := TensorProduct.mapL_nonneg hA (zero_le_one' (F →L[ℂ] F))
    have h2 := TensorProduct.mapL_nonneg (zero_le_one' (E →L[ℂ] E)) hM
    have h3 := TensorProduct.mapL_nonneg hP (zero_le_one' (F →L[ℂ] F))
    have h4 := TensorProduct.mapL_nonneg (zero_le_one' (E →L[ℂ] E)) hp
    have h5 := TensorProduct.mapL_nonneg hP hp
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 (smul_nonneg hc h2))
      (smul_nonneg ‹_› h3)) (smul_nonneg ‹_› h4)) (smul_nonneg ‹_› h5)
  have h := (ContinuousLinearMap.nonneg_iff_isPositive.1 hpos).re_inner_nonneg_right z
  rw [sub_apply, inner_sub_right, map_sub, ContinuousLinearMap.re_inner_real_smul_apply,
    re_inner_one_sub_rankOne, hz, norm_zero] at h
  linarith

/-- One refinement step: the inequality `U† (1 + D' ⊗ 1 + c 1 ⊗ N) U ≤ (1 + ε) (1 + D)` carries the
gap from `D'` to `D`. `module: refinement-gap.step` -/
theorem refinement_gap_step (D' : E →L[ℂ] E) (hD' : IsSelfAdjoint D') (Ω' : E) (hΩ' : ‖Ω'‖ = 1)
    (hD'Ω' : D' Ω' = 0) (g' : ℝ) (hg' : 0 ≤ g')
    (hgap : ∀ x, ⟪Ω', x⟫_ℂ = 0 → g' * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D' x⟫_ℂ)
    (N : F →L[ℂ] F) (hN : IsSelfAdjoint N) (ω : F) (hω : ‖ω‖ = 1) (hNω : N ω = 0)
    (hN1 : ∀ y, ⟪ω, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N y⟫_ℂ) (c : ℝ) (hc : 0 ≤ c)
    (D : K →L[ℂ] K) (hD : IsSelfAdjoint D) (Ω : K) (hΩ : ‖Ω‖ = 1) (hDΩ : D Ω = 0)
    (U : K →L[ℂ] E ⊗[ℂ] F) (hU : U† ∘L U = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : U† ∘L (1 + (D'.rTensor F + c • N.lTensor E)) ∘L U ≤ (1 + ε) • (1 + D))
    (hpos : 1 + ε < 1 + min g' c) :
    ∀ x, ⟪Ω, x⟫_ℂ = 0 → ((1 + ε)⁻¹ * (1 + min g' c) - 1) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ := by
  have hε1 : 0 < 1 + ε := by positivity
  have hγ : 0 < (1 + ε)⁻¹ * (1 + min g' c) - 1 := by
    rw [sub_pos, ← div_eq_inv_mul]
    exact (one_lt_div hε1).2 hpos
  refine (gap_form_iff_bottomEnergy D hD Ω hΩ hDΩ _ hγ).1.2
    (le_bottomEnergy_of_form_ge_of_inner_eq_zero D hD ((U†) (Ω' ⊗ₜ[ℂ] ω)) _ fun x hx ↦ ?_)
  rw [ContinuousLinearMap.adjoint_inner_left] at hx
  have h1 := (tensor_gap D' hD' Ω' hΩ' hD'Ω' g' hg' hgap N hN ω hω hNω hN1 c hc).2 (U x) hx
  have h2 := (ContinuousLinearMap.le_def.1 h).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, map_sub, ContinuousLinearMap.re_inner_real_smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, add_apply, add_apply, one_apply_eq_self, one_apply_eq_self,
    inner_add_right, inner_add_right, map_add, map_add, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq] at h2
  rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).2 hU] at h1 h2
  have h3 : (1 + ε)⁻¹ * ((1 + min g' c) * ‖x‖ ^ 2) ≤ ‖x‖ ^ 2 + RCLike.re ⟪x, D x⟫_ℂ :=
    (inv_mul_le_iff₀ hε1).2 (by linarith)
  linarith

end Single

/-- The partial products of the losses are at least `1` and at most `1 / r`. -/
private theorem one_le_prod_and_mul_prod_le {L : ℕ} {ε : ℕ → ℝ} {r : ℝ} (hε : ∀ k < L, 0 ≤ ε k)
    (hr0 : 0 < r) (hr : r * ∏ k ∈ Finset.range L, (1 + ε k) ≤ 1) {k : ℕ} (hk : k ≤ L) :
    1 ≤ ∏ i ∈ Finset.range k, (1 + ε i) ∧ r * ∏ i ∈ Finset.range k, (1 + ε i) ≤ 1 := by
  have h1 : ∀ i < L, 1 ≤ 1 + ε i := fun i hi ↦ le_add_of_nonneg_right (hε i hi)
  refine ⟨Finset.one_le_prod₀ fun i hi ↦ h1 i ((Finset.mem_range.1 hi).trans_le hk),
    le_trans (mul_le_mul_of_nonneg_left ?_ hr0.le) hr⟩
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_subset_range.2 hk)
    (fun i hi ↦ zero_le_one.trans (h1 i ((Finset.mem_range.1 hi).trans_le hk)))
    fun i hi _ ↦ h1 i (Finset.mem_range.1 hi)

/-- Along a chain of refinement steps the gap stays at least `r (1 + gstar) - 1`, where `r` controls
the product of the losses. `module: refinement-gap.chain` -/
theorem refinement_gap_chain (L : ℕ) (K F : ℕ → Type*)
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)]
    [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℂ (F k)]
    [∀ k, FiniteDimensional ℂ (F k)]
    (D : ∀ k, K k →L[ℂ] K k) (Ω : ∀ k, K k) (N : ∀ k, F k →L[ℂ] F k) (ω : ∀ k, F k)
    (U : ∀ k, K (k + 1) →L[ℂ] K k ⊗[ℂ] F k) (c ε : ℕ → ℝ) (g gstar r : ℝ)
    (hD : ∀ k ≤ L, IsSelfAdjoint (D k)) (hΩ : ∀ k ≤ L, ‖Ω k‖ = 1) (hDΩ : ∀ k ≤ L, D k (Ω k) = 0)
    (hbase : ∀ x, ⟪Ω 0, x⟫_ℂ = 0 → g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D 0 x⟫_ℂ)
    (hN : ∀ k < L, IsSelfAdjoint (N k)) (hω : ∀ k < L, ‖ω k‖ = 1) (hNω : ∀ k < L, N k (ω k) = 0)
    (hN1 : ∀ k < L, ∀ y, ⟪ω k, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N k y⟫_ℂ)
    (hU : ∀ k < L, (U k)† ∘L U k = 1) (hε : ∀ k < L, 0 ≤ ε k)
    (hstep : ∀ k < L, (U k)† ∘L (1 + ((D k).rTensor (F k) + c k • (N k).lTensor (K k))) ∘L U k ≤
      (1 + ε k) • (1 + D (k + 1)))
    (hg : gstar ≤ g) (hc : ∀ k < L, gstar ≤ c k) (hr0 : 0 < r)
    (hr : r * ∏ k ∈ Finset.range L, (1 + ε k) ≤ 1) (hmargin : 1 < r * (1 + gstar)) :
    ∀ k ≤ L, ∀ x, ⟪Ω k, x⟫_ℂ = 0 →
      (r * (1 + gstar) - 1) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D k x⟫_ℂ := by
  have hm := fun k hk ↦ one_le_prod_and_mul_prod_le hε hr0 hr (k := k) hk
  have hgs : 0 < 1 + gstar := pos_of_mul_pos_right (one_pos.trans hmargin) hr0.le
  -- the constants of the sharp form
  have hlow : ∀ k ≤ L, r * (1 + gstar) ≤ (1 + gstar) / ∏ i ∈ Finset.range k, (1 + ε i) := by
    intro k hk
    rw [le_div_iff₀ (one_pos.trans_le (hm k hk).1)]
    nlinarith [mul_le_mul_of_nonneg_right (hm k hk).2 hgs.le]
  have hsharp : ∀ k, k ≤ L → ∀ x, ⟪Ω k, x⟫_ℂ = 0 →
      ((1 + gstar) / ∏ i ∈ Finset.range k, (1 + ε i) - 1) * ‖x‖ ^ 2 ≤
        RCLike.re ⟪x, D k x⟫_ℂ := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hbase x hx)
      simpa using hg
    | succ k ih =>
      intro hk x hx
      have hkL : k < L := hk
      have hε1 : 0 < 1 + ε k := by linarith [hε k hkL]
      have hmk := one_pos.trans_le (hm k hkL.le).1
      have hγ0 : 0 ≤ (1 + gstar) / ∏ i ∈ Finset.range k, (1 + ε i) - 1 := by
        linarith [hlow k hkL.le]
      have hγc : (1 + gstar) / ∏ i ∈ Finset.range k, (1 + ε i) - 1 ≤ c k := by
        linarith [div_le_self hgs.le (hm k hkL.le).1, hc k hkL]
      have hlt : 1 + ε k < (1 + gstar) / ∏ i ∈ Finset.range k, (1 + ε i) := by
        have h1 := (hm (k + 1) hk).2
        rw [Finset.prod_range_succ] at h1
        rw [lt_div_iff₀ hmk, mul_comm]
        exact lt_of_mul_lt_mul_left (h1.trans_lt hmargin) hr0.le
      have h := refinement_gap_step (D k) (hD k hkL.le) (Ω k) (hΩ k hkL.le) (hDΩ k hkL.le) _ hγ0
        (ih hkL.le) (N k) (hN k hkL) (ω k) (hω k hkL) (hNω k hkL) (hN1 k hkL) (c k)
        (hγ0.trans hγc) (D (k + 1)) (hD _ hk) (Ω (k + 1)) (hΩ _ hk) (hDΩ _ hk) (U k) (hU k hkL)
        (ε k) (hε k hkL) (hstep k hkL) (by rw [min_eq_left hγc]; linarith) x hx
      rw [min_eq_left hγc, add_sub_cancel, ← div_eq_inv_mul, div_div,
        ← Finset.prod_range_succ] at h
      exact h
  exact fun k hk x hx ↦ (mul_le_mul_of_nonneg_right (sub_le_sub_right (hlow k hk) 1)
    (sq_nonneg _)).trans (hsharp k hk x hx)

/-- Sizes that grow at least geometrically have geometrically decaying negative powers. -/
private theorem rpow_neg_le_of_le_mul {δ β nstar : ℝ} (hδ : 0 < δ) (hβ0 : 0 < β)
    (hnstar : 0 < nstar) {n : ℕ → ℝ} {m : ℕ} (hn0 : nstar ≤ n 0)
    (hn : ∀ k, k + 1 < m → n k ≤ β * n (k + 1)) {k : ℕ} (hk : k < m) :
    n k ^ (-δ) ≤ nstar ^ (-δ) * (β ^ δ) ^ k := by
  have hsize : ∀ k, k < m → nstar ≤ β ^ k * n k := by
    intro k
    induction k with
    | zero => simpa using fun _ ↦ hn0
    | succ k ih =>
      intro hk
      calc nstar ≤ β ^ k * n k := ih (by omega)
        _ ≤ β ^ k * (β * n (k + 1)) := mul_le_mul_of_nonneg_left (hn k hk) (by positivity)
        _ = β ^ (k + 1) * n (k + 1) := by ring
  have hβk : 0 < β ^ k := pow_pos hβ0 k
  have hnk : 0 < n k := pos_of_mul_pos_right (hnstar.trans_le (hsize k hk)) hβk.le
  have h := Real.rpow_le_rpow_of_nonpos hnstar (hsize k hk) (neg_nonpos.2 hδ.le)
  rw [Real.mul_rpow hβk.le hnk.le, Real.rpow_neg hβk.le, ← Real.rpow_pow_comm hβ0.le] at h
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (by positivity)).1 h

/-- For sizes that grow at least geometrically from `nstar` and losses `ε k ≤ C (n k)^(-δ)`, the
product of the factors `1 + ε k` is at most `exp (C nstar^(-δ) / (1 - β^δ))`.
`module: refinement-gap.product` -/
theorem refinement_product_bound (C δ β nstar : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hnstar : 0 < nstar) (n ε : ℕ → ℝ) (m : ℕ) (hn0 : nstar ≤ n 0)
    (hn : ∀ k, k + 1 < m → n k ≤ β * n (k + 1)) (hε0 : ∀ k < m, 0 ≤ ε k)
    (hε : ∀ k < m, ε k ≤ C * n k ^ (-δ)) :
    Real.exp (-(C * nstar ^ (-δ) / (1 - β ^ δ))) * ∏ k ∈ Finset.range m, (1 + ε k) ≤ 1 := by
  have hθ : 0 < 1 - β ^ δ := sub_pos.2 (Real.rpow_lt_one hβ0.le hβ1 hδ)
  have hgeom : ∑ k ∈ Finset.range m, (β ^ δ) ^ k ≤ 1 / (1 - β ^ δ) := by
    rw [le_div_iff₀' hθ, mul_neg_geom_sum]
    exact sub_le_self _ (by positivity)
  have hsum : ∑ k ∈ Finset.range m, ε k ≤ C * nstar ^ (-δ) / (1 - β ^ δ) := calc
    _ ≤ ∑ k ∈ Finset.range m, C * nstar ^ (-δ) * (β ^ δ) ^ k := by
      refine Finset.sum_le_sum fun k hk ↦ (hε k (Finset.mem_range.1 hk)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (rpow_neg_le_of_le_mul hδ hβ0 hnstar hn0 hn (Finset.mem_range.1 hk)) hC
    _ ≤ C * nstar ^ (-δ) * (1 / (1 - β ^ δ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := mul_one_div _ _
  have hprod : ∏ k ∈ Finset.range m, (1 + ε k) ≤ Real.exp (∑ k ∈ Finset.range m, ε k) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) fun k _ ↦ ?_
    · linarith [hε0 k (Finset.mem_range.1 hk)]
    · linarith [Real.add_one_le_exp (ε k)]
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  exact hprod.trans (Real.exp_le_exp.2 hsum)

end CftAnyons
