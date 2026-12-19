/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FiniteOperatorAlgebra

/-! # Effect bounds for orthogonal compressions -/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- Operator order implies quadratic form order. -/
theorem re_inner_le_of_le {F G : V →L[ℂ] V} (h : F ≤ G) (x : V) :
    (⟪x, F x⟫_ℂ).re ≤ (⟪x, G x⟫_ℂ).re := by
  change RCLike.re ⟪x, F x⟫_ℂ ≤ RCLike.re ⟪x, G x⟫_ℂ
  simpa only [sub_apply, inner_sub_right, map_sub, sub_nonneg] using
    (le_def.mp h).re_inner_nonneg_right x

omit [FiniteDimensional ℂ V] in
/-- The real quadratic form on a unit vector is bounded by the operator norm. -/
theorem re_inner_apply_le_norm {F : V →L[ℂ] V} {x : V} (hx : ‖x‖ = 1) :
    (⟪x, F x⟫_ℂ).re ≤ ‖F‖ := calc
  _ ≤ ‖x‖ * ‖F x‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  _ ≤ ‖F‖ := by rw [hx, one_mul]; simpa only [hx, mul_one] using F.le_opNorm x

omit [FiniteDimensional ℂ V] in
/-- An operator bounded above by the identity has expectation at most one on unit vectors. -/
theorem re_inner_effect_le_one {F : V →L[ℂ] V} (hF : F ≤ 1) {x : V} (hx : ‖x‖ = 1) :
    (⟪x, F x⟫_ℂ).re ≤ 1 := by
  simpa only [one_apply_eq_self, inner_self_eq_one_of_norm_eq_one hx, Complex.one_re]
    using re_inner_le_of_le hF x

omit [FiniteDimensional ℂ V] in
/-- On a unit vector in the subspace, the original expectation is bounded by the norm
of the compression. -/
theorem re_inner_le_norm_compression (U : Submodule ℂ V) [U.HasOrthogonalProjection]
    (F : V →L[ℂ] V) {x : V} (hx : x ∈ U) (hn : ‖x‖ = 1) :
    (⟪x, F x⟫_ℂ).re ≤ ‖U.starProjection ∘L F ∘L U.starProjection‖ := by
  have hp : U.starProjection x = x := U.starProjection_eq_self_iff.mpr hx
  have he : ⟪x, (U.starProjection ∘L F ∘L U.starProjection) x⟫_ℂ = ⟪x, F x⟫_ℂ := by
    rw [comp_apply, comp_apply, hp]
    exact (U.starProjection_isSymmetric x (F x)).symm.trans
      (congrArg (fun y : V ↦ ⟪y, F x⟫_ℂ) hp)
  rw [← he]
  exact re_inner_apply_le_norm hn

/-- Uniform preparation from one vector bounds the norm of the compression of an effect. -/
theorem compression_le_of_preparation (D : StarSubalgebra ℂ (V →L[ℂ] V))
    (Ω : V) (U : Submodule ℂ V) {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hprep : ∀ ξ ∈ U, ‖ξ‖ = 1 →
      ∃ A ∈ Set.centralizer (D : Set (V →L[ℂ] V)), ‖A‖ ≤ C ∧ ‖ξ - A Ω‖ ≤ a)
    {F : V →L[ℂ] V} (hFD : F ∈ D) (hF : 0 ≤ F) (hF' : F ≤ 1) :
    ‖U.starProjection ∘L F ∘L U.starProjection‖ ≤
      (a + C * √((⟪Ω, F Ω⟫_ℂ).re)) ^ 2 := by
  let S := CFC.sqrt F
  have hSD : S ∈ D := D.sqrt_mem_of_finiteDimensional hFD hF
  have hS : star S = S := (CFC.sqrt_nonneg F).isSelfAdjoint.star_eq
  have hSS : S * S = F := CFC.sqrt_mul_sqrt_self F hF
  have hsq (x : V) : ‖S x‖ ^ 2 = (⟪x, F x⟫_ℂ).re := by
    rw [apply_norm_sq_eq_inner_adjoint_right, ← star_eq_adjoint, hS]
    change (⟪x, (S * S) x⟫_ℂ).re = _
    rw [hSS]
  have hc (x : V) : ‖S x‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hsq]
    have hself : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    simpa only [one_apply_eq_self, hself] using re_inner_le_of_le hF' x
  have hv : ‖S Ω‖ = √((⟪Ω, F Ω⟫_ℂ).re) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  let c := a + C * ‖S Ω‖
  have hc₀ : 0 ≤ c := add_nonneg ha (mul_nonneg hC (norm_nonneg _))
  let T := S ∘L U.subtypeL
  have hT : ‖T‖ ≤ c := by
    apply opNorm_le_of_unit_norm hc₀
    intro ξ hξ
    obtain ⟨A, hA, hAC, herror⟩ := hprep ξ ξ.property hξ
    have hcomm : S (A Ω) = A (S Ω) := DFunLike.congr_fun (hA S hSD) Ω
    change ‖S (ξ : V)‖ ≤ c
    calc
      _ = ‖S ((ξ : V) - A Ω) + A (S Ω)‖ := by rw [← hcomm, ← map_add, sub_add_cancel]
      _ ≤ ‖S ((ξ : V) - A Ω)‖ + ‖A (S Ω)‖ := norm_add_le _ _
      _ ≤ c := add_le_add ((hc _).trans herror)
        ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hAC (norm_nonneg _)))
  let R := S ∘L U.starProjection
  have hR : ‖R‖ ≤ c := (opNorm_comp_le T U.orthogonalProjectionOnto).trans
    ((mul_le_mul_of_nonneg_left U.orthogonalProjectionOnto_norm_le (norm_nonneg T)).trans
      (by simpa only [mul_one] using hT))
  have hRstar : star R * R = U.starProjection ∘L F ∘L U.starProjection := by
    change star (S * U.starProjection) * (S * U.starProjection) = _
    rw [star_mul, (isSelfAdjoint_starProjection U).star_eq, hS, mul_assoc,
      ← mul_assoc S S, hSS]
    rfl
  rw [← hv, ← hRstar, CStarRing.norm_star_mul_self, ← pow_two]
  exact (sq_le_sq₀ (norm_nonneg _) hc₀).mpr hR

end ContinuousLinearMap
