/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LowBand
public import CftAnyons.Results.Carrier.SpectralGap

/-!
# A perturbed gapped kernel: dimension of the low band and both angle estimates

In the low-band setting `LowBand U A B β Γ` on finite-dimensional spaces let `P = U ∘L U†`, let
`β ≤ c < Γ - β` and let `Q` be the spectral projection of `A + B` below `c`. Then `Q` has the rank
of `P` and does not depend on `c`, the operator `A + B` is bounded by `β` on the range of `Q` and at
least `Γ - β` on the complement, and the ranges of `P` and `Q` are close. No constant depends on a
dimension.

## Main results

* `CftAnyons.LowBand.finrank_eq`
* `CftAnyons.LowBand.norm_comp_proj_le`
* `CftAnyons.LowBand.le_re_inner`
* `CftAnyons.LowBand.norm_compl_comp_proj_le`
* `CftAnyons.LowBand.norm_proj_compl_comp_le`
-/

public section

open Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

/-- If `m ‖u‖ ^ 2 ≤ re ⟪u, v⟫` and `‖v‖ ≤ r`, then `m ‖u‖ ≤ r`. -/
private theorem mul_norm_le_of_re_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u v : H} {m r : ℝ} (h : m * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, v⟫_ℂ) (hv : ‖v‖ ≤ r) : m * ‖u‖ ≤ r := by
  rcases (norm_nonneg u).eq_or_lt with hu | hu
  · simpa [← hu] using (norm_nonneg v).trans hv
  · refine le_of_mul_le_mul_right ?_ hu
    nlinarith [re_inner_le_norm (𝕜 := ℂ) u v, mul_le_mul_of_nonneg_left hv hu.le]

namespace LowBand

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {U : K →L[ℂ] H} {A B : H →L[ℂ] H} {β Γ c : ℝ}

attribute [local instance] FiniteDimensional.completeSpace_complex

/-- The bound of the perturbation is nonnegative. `db: low-band-setting` -/
theorem nonneg (h : LowBand U A B β Γ) : 0 ≤ β :=
  (norm_nonneg B).trans h.norm_le

/-- The gap is positive. `db: low-band-setting` -/
theorem gap_pos (h : LowBand U A B β Γ) : 0 < Γ := by
  linarith [h.nonneg, h.four_mul_lt]

/-- The operator `U ∘L U†` is the orthogonal projection onto the range of `U`.
`db: low-band-setting` -/
theorem comp_adjoint_eq (h : LowBand U A B β Γ) :
    U ∘L U† = (LinearMap.range (U : K →ₗ[ℂ] H)).starProjection := by
  ext x
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact LinearMap.mem_range_self (U : K →ₗ[ℂ] H) ((U†) x)
  · rintro _ ⟨k, rfl⟩
    have hk (y : K) : (U†) (U y) = y := DFunLike.congr_fun h.adjoint_comp_self y
    rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_right, map_sub]
    simp [hk]

/-- The unperturbed operator is self-adjoint. `db: low-band-setting` -/
theorem isSelfAdjoint_left (h : LowBand U A B β Γ) : IsSelfAdjoint A := by
  have h₁ : IsSelfAdjoint (Γ • (1 - U ∘L U†)) := by
    rw [h.comp_adjoint_eq]
    exact (IsSelfAdjoint.all Γ).smul
      ((IsSelfAdjoint.one (H →L[ℂ] H)).sub (isSelfAdjoint_starProjection _))
  simpa using (ContinuousLinearMap.le_def.1 h.smul_compl_le).isSelfAdjoint.add h₁

/-- The perturbed operator is self-adjoint. `db: low-band-setting` -/
theorem isSelfAdjoint_add (h : LowBand U A B β Γ) : IsSelfAdjoint (A + B) :=
  h.isSelfAdjoint_left.add h.isSelfAdjoint

/-- The quadratic form of the unperturbed operator is at least `Γ ‖x - P x‖ ^ 2`. -/
private theorem mul_norm_sub_sq_le (h : LowBand U A B β Γ) (x : H) :
    Γ * ‖x - (LinearMap.range (U : K →ₗ[ℂ] H)).starProjection x‖ ^ 2 ≤
      RCLike.re ⟪x, A x⟫_ℂ := by
  have h₁ := (ContinuousLinearMap.le_def.1 h.smul_compl_le).re_inner_nonneg_right x
  rw [h.comp_adjoint_eq] at h₁
  set W := LinearMap.range (U : K →ₗ[ℂ] H)
  have h₂ : ⟪x, x - W.starProjection x⟫_ℂ = ⟪x - W.starProjection x, x - W.starProjection x⟫_ℂ := by
    rw [← sub_eq_zero, ← inner_sub_left, sub_sub_cancel]
    exact W.sub_starProjection_mem_orthogonal x _ (W.starProjection_apply_mem x)
  have h₃ : RCLike.re ⟪x, (Γ • (1 - W.starProjection)) x⟫_ℂ =
      Γ * ‖x - W.starProjection x‖ ^ 2 := by
    rw [smul_apply, sub_apply, one_apply_eq_self, inner_smul_right_eq_smul, h₂, RCLike.smul_re,
      inner_self_eq_norm_sq]
  rw [sub_apply, inner_sub_right, map_sub, h₃] at h₁
  linarith

/-- The perturbation moves a vector by at most `β ‖x‖`. -/
private theorem norm_apply_le (h : LowBand U A B β Γ) (x : H) : ‖B x‖ ≤ β * ‖x‖ :=
  B.le_of_opNorm_le h.norm_le x

/-- The quadratic form of the perturbation is at most `β ‖x‖ ^ 2` in absolute value. -/
private theorem abs_re_inner_le (h : LowBand U A B β Γ) (x : H) :
    |RCLike.re ⟪x, B x⟫_ℂ| ≤ β * ‖x‖ ^ 2 := by
  refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm x (B x)).trans ?_)
  nlinarith [h.norm_apply_le x, norm_nonneg x]

/-- The unperturbed operator vanishes on the range of `U`. -/
private theorem apply_eq_zero (h : LowBand U A B β Γ) {x : H}
    (hx : x ∈ LinearMap.range (U : K →ₗ[ℂ] H)) : A x = 0 := by
  have h₁ := DFunLike.congr_fun h.comp_proj x
  rw [h.comp_adjoint_eq] at h₁
  simpa [Submodule.starProjection_eq_self_iff.2 hx] using h₁

private theorem form_le (h : LowBand U A B β Γ) : ∀ x ∈ LinearMap.range (U : K →ₗ[ℂ] H),
    RCLike.re ⟪x, (A + B) x⟫_ℂ ≤ β * ‖x‖ ^ 2 := fun x hx ↦ by
  rw [add_apply, h.apply_eq_zero hx, zero_add]
  exact (le_abs_self _).trans (h.abs_re_inner_le x)

private theorem le_form (h : LowBand U A B β Γ) : ∀ x ∈ (LinearMap.range (U : K →ₗ[ℂ] H))ᗮ,
    (Γ - β) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (A + B) x⟫_ℂ := fun x hx ↦ by
  have h₁ := h.mul_norm_sub_sq_le x
  rw [(Submodule.starProjection_apply_eq_zero_iff _).2 hx, sub_zero] at h₁
  rw [add_apply, inner_add_right, map_add]
  linarith [neg_le_of_abs_le (h.abs_re_inner_le x)]

private theorem lt_sub (h : LowBand U A B β Γ) : β < Γ - β := by
  linarith [h.nonneg, h.four_mul_lt]

/-- The low band of the perturbed operator is the same for all levels `c ∈ [β, Γ - β)` and has the
dimension of `K`, which is the rank of `U ∘L U†`. `module: low-band-angles.rank` -/
theorem finrank_eq (h : LowBand U A B β Γ) (hc : β ≤ c) (hc' : c < Γ - β) :
    spectralSubspaceLE (A + B) c = spectralSubspaceLE (A + B) β ∧
      finrank ℂ (spectralSubspaceLE (A + B) c) = finrank ℂ K ∧
      finrank ℂ (LinearMap.range (U ∘L U† : H →ₗ[ℂ] H)) = finrank ℂ K := by
  have hinj : Function.Injective (U : K →ₗ[ℂ] H) :=
    Function.LeftInverse.injective (g := U†) (DFunLike.congr_fun h.adjoint_comp_self)
  have hdim := LinearMap.finrank_range_of_inj hinj
  obtain ⟨h₁, h₂⟩ := finrank_spectralSubspaceLE_of_gap (A + B) h.isSelfAdjoint_add _ β (Γ - β)
    h.lt_sub h.form_le h.le_form c hc hc'
  refine ⟨h₁, h₂.trans hdim, ?_⟩
  rw [h.comp_adjoint_eq, Submodule.range_starProjection, hdim]

/-- The perturbed operator is at least `Γ - β` on the orthogonal complement of its low band.
`module: low-band-angles.high_form` -/
theorem le_re_inner (h : LowBand U A B β Γ) (hc : β ≤ c) (hc' : c < Γ - β) :
    ∀ x ∈ (spectralSubspaceLE (A + B) c)ᗮ,
      (Γ - β) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (A + B) x⟫_ℂ :=
  le_re_inner_of_gap (A + B) h.isSelfAdjoint_add _ β (Γ - β) h.lt_sub h.form_le h.le_form c hc hc'

/-- The perturbed operator is bounded by `β` on its low band, for vectors and for the operator. -/
private theorem norm_low_le (h : LowBand U A B β Γ) (hc : β ≤ c) (hc' : c < Γ - β) :
    (∀ x ∈ spectralSubspaceLE (A + B) c, ‖(A + B) x‖ ≤ β * ‖x‖) ∧
      ‖(A + B) ∘L (spectralSubspaceLE (A + B) c).starProjection‖ ≤ β := by
  have hlow (y : H) : -β * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, (A + B) y⟫_ℂ := by
    rw [add_apply, inner_add_right, map_add]
    have h₁ : 0 ≤ RCLike.re ⟪y, A y⟫_ℂ :=
      (mul_nonneg h.gap_pos.le (sq_nonneg _)).trans (h.mul_norm_sub_sq_le y)
    linarith [neg_le_of_abs_le (h.abs_re_inner_le y)]
  rw [(h.finrank_eq hc hc').1]
  simpa [abs_of_nonneg h.nonneg] using
    norm_apply_le_of_mem_spectralSubspaceLE (A + B) h.isSelfAdjoint_add (-β) β hlow

/-- The perturbed operator is bounded by `β` on its low band. `module: low-band-angles.low_norm` -/
theorem norm_comp_proj_le (h : LowBand U A B β Γ) (hc : β ≤ c) (hc' : c < Γ - β) :
    ‖(A + B) ∘L (spectralSubspaceLE (A + B) c).starProjection‖ ≤ β :=
  (h.norm_low_le hc hc').2

/-- The low band of the perturbed operator is close to the range of `U`.
`module: low-band-angles.angle` -/
theorem norm_compl_comp_proj_le (h : LowBand U A B β Γ) (hc : β ≤ c) (hc' : c < Γ - β) :
    ‖(1 - U ∘L U†) ∘L (spectralSubspaceLE (A + B) c).starProjection‖ ≤ 2 * β / Γ := by
  have hβ := h.nonneg
  have hΓ := h.gap_pos
  rw [h.comp_adjoint_eq]
  set W := LinearMap.range (U : K →ₗ[ℂ] H)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set z := (spectralSubspaceLE (A + B) c).starProjection x with hz
  have hzx : ‖z‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ x
  change ‖z - W.starProjection z‖ ≤ _
  have hA : A (z - W.starProjection z) = (A + B) z - B z := by
    simp [h.apply_eq_zero (W.starProjection_apply_mem z)]
  have hAn : ‖A (z - W.starProjection z)‖ ≤ 2 * β * ‖z‖ := by
    rw [hA]
    refine (norm_sub_le _ _).trans ?_
    linarith [(h.norm_low_le hc hc').1 z (Submodule.starProjection_apply_mem _ x),
      h.norm_apply_le z]
  have hform := h.mul_norm_sub_sq_le (z - W.starProjection z)
  rw [(Submodule.starProjection_apply_eq_zero_iff _).2 (W.sub_starProjection_mem_orthogonal z),
    sub_zero] at hform
  have key := mul_norm_le_of_re_inner hform hAn
  rw [div_mul_eq_mul_div, le_div_iff₀ hΓ, mul_comm]
  exact key.trans (by gcongr)

/-- The range of `U` is close to the low band of the perturbed operator.
`module: low-band-angles.angle_rev` -/
theorem norm_proj_compl_comp_le (h : LowBand U A B β Γ) (hc : β ≤ c) (hc' : c < Γ - β) :
    ‖(1 - (spectralSubspaceLE (A + B) c).starProjection) ∘L (U ∘L U†)‖ ≤ β / (Γ - β) ∧
      β / (Γ - β) ≤ 2 * β / Γ := by
  have hβ := h.nonneg
  have hΓ := h.gap_pos
  have hgap : 0 < Γ - β := hβ.trans_lt h.lt_sub
  refine ⟨?_, ?_⟩
  · rw [h.comp_adjoint_eq]
    set W := LinearMap.range (U : K →ₗ[ℂ] H)
    set E := spectralSubspaceLE (A + B) c with hE
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    set w := W.starProjection x
    have hwx : ‖w‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ x
    change ‖w - E.starProjection w‖ ≤ _
    have hTw : ‖(A + B) w‖ ≤ β * ‖w‖ := by
      rw [add_apply, h.apply_eq_zero (W.starProjection_apply_mem x), zero_add]
      exact h.norm_apply_le w
    have hcomm : (A + B) (E.starProjection w) = E.starProjection ((A + B) w) :=
      DFunLike.congr_fun
        (commute_starProjection_spectralSubspaceLE (A + B) h.isSelfAdjoint_add c).eq w
    have hTu : ‖(A + B) (w - E.starProjection w)‖ ≤ β * ‖w‖ := by
      rw [map_sub, hcomm, ← Submodule.starProjection_orthogonal_val]
      exact (Submodule.norm_starProjection_apply_le _ _).trans hTw
    have key := mul_norm_le_of_re_inner
      (h.le_re_inner hc hc' _ (E.sub_starProjection_mem_orthogonal w)) hTu
    rw [div_mul_eq_mul_div, le_div_iff₀ hgap, mul_comm]
    exact key.trans (by gcongr)
  · rw [div_le_div_iff₀ hgap hΓ]
    nlinarith [h.four_mul_lt]

end LowBand

end CftAnyons
