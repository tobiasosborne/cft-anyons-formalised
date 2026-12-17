/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PolarIsometry
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The polar isometry of an isometry into a nearby projection

Let `U : K → H` be an isometry between finite-dimensional complex inner product spaces and `Q` a
projection on `H` with `‖(1 - Q) U‖ ≤ ε ≤ 1 / 2`. Then `polarIsometry U Q` is an isometry into the
range of `Q` with distance at most `2 ε` from `U`, and it is onto the range of `Q` if the dimensions
agree. No constant depends on a dimension.

## Main results

* `CftAnyons.polarIsometry_gram_bounds`
* `CftAnyons.adjoint_comp_polarIsometry`
* `CftAnyons.comp_polarIsometry`
* `CftAnyons.polarIsometry_comp_adjoint`
* `CftAnyons.norm_polarIsometry_sub_le`
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace NNReal

namespace CftAnyons

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

variable (U : K →L[ℂ] H) (hU : U† ∘L U = 1) (Q : H →L[ℂ] H) (hQ : IsStarProjection Q) (ε : ℝ)
  (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hQU : ‖(1 - Q) ∘L U‖ ≤ ε)

omit [FiniteDimensional ℂ K] in
/-- An operator whose quadratic form is real and nonnegative is positive. -/
private theorem isPositive_of_inner_eq {T : K →L[ℂ] K} (r : K → ℝ) (hr : ∀ k, 0 ≤ r k)
    (h : ∀ k, ⟪k, T k⟫_ℂ = r k) : T.IsPositive := by
  refine T.isPositive_iff_complex.2 fun k ↦ ?_
  rw [← inner_conj_symm, h]
  simpa using hr k

include hQ in
/-- The quadratic form of `U† Q U` is the squared norm of `Q U k`. -/
private theorem inner_gram_apply (k : K) :
    ⟪k, (U† ∘L Q ∘L U) k⟫_ℂ = (‖Q (U k)‖ ^ 2 : ℝ) := by
  have h₁ : Q (Q (U k)) = Q (U k) := DFunLike.congr_fun hQ.isIdempotentElem.eq (U k)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, ← h₁, ← ContinuousLinearMap.adjoint_inner_left,
    hQ.isSelfAdjoint.adjoint_eq, h₁, inner_self_eq_norm_sq_to_K]
  norm_cast

include hQ in
/-- Pythagoras for the projection `Q`. -/
private theorem norm_sq_add_norm_sq (x : H) : ‖Q x‖ ^ 2 + ‖(1 - Q) x‖ ^ 2 = ‖x‖ ^ 2 := by
  obtain ⟨W, _, rfl⟩ := isStarProjection_iff_eq_starProjection.1 hQ
  rw [← W.starProjection_orthogonal']
  exact (W.norm_sq_eq_add_norm_sq_starProjection x).symm

include hU hQ hε hε' hQU

/-- If an isometry `U` leaves the projection `Q` by at most `ε ≤ 1 / 2`, then
`1 - ε ^ 2 ≤ U† Q U ≤ 1`, and `U† Q U` is invertible. `module: polar-isometry.lower` -/
theorem polarIsometry_gram_bounds :
    (1 - ε ^ 2) • (1 : K →L[ℂ] K) ≤ U† ∘L Q ∘L U ∧ U† ∘L Q ∘L U ≤ 1 ∧
      IsUnit (U† ∘L Q ∘L U) := by
  have hm : 0 < 1 - ε ^ 2 := by nlinarith
  have hpyth (k : K) : ‖Q (U k)‖ ^ 2 + ‖(1 - Q) (U k)‖ ^ 2 = ‖k‖ ^ 2 := by
    rw [norm_sq_add_norm_sq Q hQ, U.norm_map_iff_adjoint_comp_self.2 hU]
  have hle (k : K) : (1 - ε ^ 2) * ‖k‖ ^ 2 ≤ ‖Q (U k)‖ ^ 2 := by
    have h : ‖(1 - Q) (U k)‖ ^ 2 ≤ (ε * ‖k‖) ^ 2 := by
      gcongr
      exact ((1 - Q) ∘L U).le_of_opNorm_le hQU k
    linarith [hpyth k]
  have hself (k : K) : ⟪k, k⟫_ℂ = (‖k‖ ^ 2 : ℝ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  refine ⟨?_, ?_, ?_⟩
  · refine isPositive_of_inner_eq (fun k ↦ ‖Q (U k)‖ ^ 2 - (1 - ε ^ 2) * ‖k‖ ^ 2)
      (fun k ↦ sub_nonneg.2 (hle k)) fun k ↦ ?_
    rw [sub_apply, inner_sub_right, inner_gram_apply U Q hQ, smul_apply, one_apply_eq_self,
      inner_smul_right_eq_smul, hself, Complex.real_smul]
    norm_cast
  · refine isPositive_of_inner_eq (fun k ↦ ‖k‖ ^ 2 - ‖Q (U k)‖ ^ 2)
      (fun k ↦ by linarith [hpyth k, sq_nonneg ‖(1 - Q) (U k)‖]) fun k ↦ ?_
    rw [sub_apply, inner_sub_right, inner_gram_apply U Q hQ, one_apply_eq_self, hself]
    norm_cast
  · refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨_, hm.le⟩) hm fun k ↦ ?_
    rw [norm_inner_symm, inner_gram_apply U Q hQ, Complex.norm_real, norm_pow, norm_norm, mul_comm]
    exact hle k

omit hU hε hε' hQU in
/-- The Gram operator `U† Q U` is nonnegative. -/
private theorem gram_nonneg : 0 ≤ U† ∘L Q ∘L U := by
  rw [ContinuousLinearMap.le_def, sub_zero]
  exact isPositive_of_inner_eq _ (fun k ↦ sq_nonneg _) (inner_gram_apply U Q hQ)

/-- The polar isometry is an isometry. `module: polar-isometry.isometry` -/
theorem adjoint_comp_polarIsometry : (polarIsometry U Q)† ∘L polarIsometry U Q = 1 := by
  have hX := gram_nonneg U Q hQ
  have hunit := (polarIsometry_gram_bounds U hU Q hQ ε hε hε' hQU).2.2
  have hR : IsSelfAdjoint ((U† ∘L Q ∘L U) ^ (-(1 / 2) : ℝ)) := .of_nonneg CFC.rpow_nonneg
  have hQQ : Q ∘L Q = Q := hQ.isIdempotentElem.eq
  have key : (U† ∘L Q ∘L U) ^ (-(1 / 2) : ℝ) * (U† ∘L Q ∘L U) *
      (U† ∘L Q ∘L U) ^ (-(1 / 2) : ℝ) = 1 := by
    nth_rw 2 [← CFC.rpow_one (U† ∘L Q ∘L U)]
    rw [← CFC.rpow_add hunit, ← CFC.rpow_add hunit]
    norm_num [CFC.rpow_zero _ hX]
  refine Eq.trans ?_ key
  rw [polarIsometry, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    hR.adjoint_eq, hQ.isSelfAdjoint.adjoint_eq]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc Q Q, hQQ]

omit hU hε hε' hQU in
/-- The range of the polar isometry lies in the range of the projection.
The identity follows from idempotence for any value of the power. The Gram bounds give
invertibility in the nearby-projection setting.
`module: polar-isometry.range` -/
theorem comp_polarIsometry : Q ∘L polarIsometry U Q = polarIsometry U Q := by
  rw [polarIsometry, ← ContinuousLinearMap.comp_assoc]
  exact congrArg (· ∘L _) hQ.isIdempotentElem.eq

/-- The polar isometry maps onto the range of the projection if the dimensions agree.
`module: polar-isometry.onto` -/
theorem polarIsometry_comp_adjoint
    (hdim : Module.finrank ℂ (LinearMap.range (Q : H →ₗ[ℂ] H)) = Module.finrank ℂ K) :
    polarIsometry U Q ∘L (polarIsometry U Q)† = Q := by
  have hV := adjoint_comp_polarIsometry U hU Q hQ ε hε hε' hQU
  have hQV := comp_polarIsometry U Q hQ
  set V := polarIsometry U Q
  have hinj : Function.Injective (V : K →ₗ[ℂ] H) :=
    Function.LeftInverse.injective (g := V†) (DFunLike.congr_fun hV)
  have hrange : LinearMap.range (V : K →ₗ[ℂ] H) = LinearMap.range (Q : H →ₗ[ℂ] H) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_
      ((LinearMap.finrank_range_of_inj hinj).trans hdim.symm)
    rintro _ ⟨k, rfl⟩
    exact ⟨V k, DFunLike.congr_fun hQV k⟩
  have h₁ : (V ∘L V†) ∘L Q = Q := by
    ext x
    obtain ⟨k, hk⟩ : Q x ∈ LinearMap.range (V : K →ₗ[ℂ] H) := hrange ▸ LinearMap.mem_range_self _ x
    have h₂ : (V†) (V k) = k := DFunLike.congr_fun hV k
    simpa [← hk] using congrArg V h₂
  have h₂ := congrArg ContinuousLinearMap.adjoint h₁
  rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hQ.isSelfAdjoint.adjoint_eq,
    ← ContinuousLinearMap.comp_assoc, hQV] at h₂

/-- The inverse square root of `U† Q U` is close to the identity. -/
private theorem norm_rpow_sub_one_le :
    ‖(U† ∘L Q ∘L U) ^ (-(1 / 2) : ℝ) - 1‖ ≤ ε ^ 2 / (1 - ε ^ 2) := by
  have hX := gram_nonneg U Q hQ
  obtain ⟨hlow, hup, -⟩ := polarIsometry_gram_bounds U hU Q hQ ε hε hε' hQU
  set X := U† ∘L Q ∘L U
  have hm : 0 < 1 - ε ^ 2 := by nlinarith
  have hXs : IsSelfAdjoint X := .of_nonneg hX
  rw [← Algebra.algebraMap_eq_smul_one, algebraMap_le_iff_le_spectrum hXs] at hlow
  rw [← map_one (algebraMap ℝ (K →L[ℂ] K)), le_algebraMap_iff_spectrum_le hXs] at hup
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-(1 / 2) : ℝ)) (spectrum ℝ X) :=
    continuousOn_id.rpow_const fun x hx ↦ .inl (hm.trans_le (hlow x hx)).ne'
  rw [CFC.rpow_eq_cfc_real hX, ← cfc_const_one ℝ X, ← cfc_sub _ _ X hcont continuousOn_const]
  refine norm_cfc_le (by positivity) fun x hx ↦ ?_
  have hx0 : 0 < x := hm.trans_le (hlow x hx)
  have h₁ : 1 ≤ x ^ (-(1 / 2) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 (hup x hx)
    (by norm_num)
  have h₂ : x ^ (-(1 / 2) : ℝ) ≤ x⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 (hup x hx) (by norm_num)
  have h₃ : x⁻¹ ≤ (1 - ε ^ 2)⁻¹ := by gcongr; exact hlow x hx
  have h₄ : ε ^ 2 / (1 - ε ^ 2) = (1 - ε ^ 2)⁻¹ - 1 := by field_simp; ring
  rw [Real.norm_of_nonneg (sub_nonneg.2 h₁), h₄]
  linarith

/-- The polar isometry is close to the isometry: the distance is at most
`ε + ε ^ 2 / (1 - ε ^ 2) ≤ 2 ε`. `module: polar-isometry.close` -/
theorem norm_polarIsometry_sub_le :
    ‖polarIsometry U Q - U‖ ≤ ε + ε ^ 2 / (1 - ε ^ 2) ∧ ε + ε ^ 2 / (1 - ε ^ 2) ≤ 2 * ε := by
  have hm : 0 < 1 - ε ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · have hdecomp : polarIsometry U Q - U =
        (Q ∘L U) ∘L ((U† ∘L Q ∘L U) ^ (-(1 / 2) : ℝ) - 1) - (1 - Q) ∘L U := by
      ext k
      simp [polarIsometry]
    have hQUn : ‖Q ∘L U‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun k ↦ ?_
      rw [ContinuousLinearMap.comp_apply, one_mul, ← U.norm_map_iff_adjoint_comp_self.2 hU k]
      exact Q.le_of_opNorm_le (IsStarProjection.norm_le Q hQ) (U k) |>.trans_eq (one_mul _)
    rw [hdecomp, add_comm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hQU)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hQUn).trans
      (norm_rpow_sub_one_le U hU Q hQ ε hε hε' hQU)
  · rw [two_mul]
    gcongr
    rw [div_le_iff₀ hm]
    nlinarith [mul_nonneg hε (by nlinarith : 0 ≤ 1 - ε - ε ^ 2)]

end CftAnyons
