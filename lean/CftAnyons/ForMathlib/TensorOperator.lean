/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # Tensor products of Hilbert-space operators -/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The tensor product of the identity operators is the identity operator. -/
@[simp] theorem mapL_one_one :
    mapL (1 : E →L[ℂ] E) (1 : F →L[ℂ] F) = 1 := mapL_id_id

/-- Tensoring with a fixed operator is additive in the left input. -/
theorem mapL_sub_left (A B : E →L[ℂ] E) (C : F →L[ℂ] F) :
    mapL (A - B) C = mapL A C - mapL B C := by
  apply ContinuousLinearMap.coe_inj.mp
  ext x y
  simp [sub_tmul]

/-- Tensoring with a fixed operator is additive in the right input. -/
theorem mapL_sub_right (A : E →L[ℂ] E) (B C : F →L[ℂ] F) :
    mapL A (B - C) = mapL A B - mapL A C := by
  apply ContinuousLinearMap.coe_inj.mp
  ext x y
  simp [tmul_sub]

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace (E ⊗[ℂ] F)]

/-- Tensoring positive operators preserves positivity. -/
theorem mapL_nonneg {A : E →L[ℂ] E} {B : F →L[ℂ] F} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ mapL A B := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  simpa only [ContinuousLinearMap.star_eq_adjoint, adjoint_mapL, ← mapL_mul]
    using star_mul_self_nonneg (mapL C D)

end TensorProduct

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Exponentiation commutes with tensoring an operator with the identity on the right. -/
theorem rTensor_exp [CompleteSpace E] [CompleteSpace (E ⊗[ℂ] F)] (T : E →L[ℂ] E) :
    (NormedSpace.exp T).rTensor F = NormedSpace.exp (T.rTensor F) := by
  let f : (E →L[ℂ] E) →+* ((E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) :=
    { toFun := (·.rTensor F), map_one' := rTensor_one _, map_zero' := rTensor_zero _,
      map_mul' := rTensor_mul _, map_add' := rTensor_add _ }
  let L : (E →L[ℂ] E) →ₗ[ℂ] ((E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) :=
    { toFun := f, map_add' := f.map_add, map_smul' := rTensor_smul _ }
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let : Algebra ℚ ((E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) := RestrictScalars.algebra ℚ ℂ _
  have hf : Continuous f := (L.mkContinuous 1 fun A ↦
    show ‖A.rTensor F‖ ≤ 1 * ‖A‖ by rw [one_mul]; exact A.norm_rTensor_le F).continuous
  exact NormedSpace.map_exp f hf T


/-- Exponentiation commutes with tensoring an operator with the identity on the left. -/
theorem lTensor_exp [CompleteSpace F] [CompleteSpace (E ⊗[ℂ] F)] (T : F →L[ℂ] F) :
    (NormedSpace.exp T).lTensor E = NormedSpace.exp (T.lTensor E) := by
  let f : (F →L[ℂ] F) →+* ((E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) :=
    { toFun := (·.lTensor E), map_one' := lTensor_one _, map_zero' := lTensor_zero _,
      map_mul' := lTensor_mul _, map_add' := lTensor_add _ }
  let L : (F →L[ℂ] F) →ₗ[ℂ] ((E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) :=
    { toFun := f, map_add' := f.map_add, map_smul' := lTensor_smul _ }
  let : NormedAlgebra ℚ (F →L[ℂ] F) := .restrictScalars ℚ ℂ _
  let : Algebra ℚ ((E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) := RestrictScalars.algebra ℚ ℂ _
  have hf : Continuous f := (L.mkContinuous 1 fun A ↦
    show ‖A.lTensor E‖ ≤ 1 * ‖A‖ by rw [one_mul]; exact A.norm_lTensor_le E).continuous
  exact NormedSpace.map_exp f hf T

end ContinuousLinearMap
