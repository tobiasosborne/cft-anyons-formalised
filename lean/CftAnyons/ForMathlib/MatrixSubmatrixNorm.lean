/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-! # The operator norm of a submatrix, and the defect of a bounded matrix -/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Restricting a square matrix along an injective map of the indices does not increase its operator
norm. -/
theorem l2_opNorm_submatrix_le (M : Matrix J J ℂ) {f : I → J} (hf : Function.Injective f) :
    ‖M.submatrix f f‖ ≤ ‖M‖ := by
  let E : Matrix J I ℂ := (1 : Matrix J J ℂ).submatrix id f
  have hE : Eᴴ * E = 1 := by
    ext i j
    simp [E, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff, eq_comm]
  have hM : M.submatrix f f = Eᴴ * (M * E) := by
    ext i j
    simp [E, Matrix.mul_apply, Matrix.one_apply]
  have hone : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
    obtain h | h := subsingleton_or_nontrivial (Matrix I I ℂ)
    · rw [Subsingleton.elim (1 : Matrix I I ℂ) 0, norm_zero]
      exact zero_le_one
    · exact CStarRing.norm_one.le
  have hE₁ : ‖E‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self E
    rw [hE] at h
    nlinarith [norm_nonneg E]
  calc _ ≤ ‖Eᴴ‖ * (‖M‖ * ‖E‖) := by
        rw [hM]
        exact (l2_opNorm_mul _ _).trans (by gcongr; exact l2_opNorm_mul _ _)
    _ ≤ 1 * (‖M‖ * 1) := by rw [l2_opNorm_conjTranspose]; gcongr
    _ = _ := by ring

/-- If the operator norm of `A` is at most `κ`, then `κ² - A Aᴴ` is a product `L Lᴴ`. -/
theorem exists_defect_eq_mul_conjTranspose {A : Matrix I I ℂ} {κ : ℝ} (hA : ‖A‖ ≤ κ) :
    ∃ L : Matrix I I ℂ, (κ ^ 2 : ℂ) • 1 - A * Aᴴ = L * Lᴴ := by
  open scoped MatrixOrder in
  have h : A * Aᴴ ≤ (κ ^ 2 : ℂ) • 1 := by
    refine (CStarAlgebra.mul_star_le_algebraMap_norm_sq (a := A)).trans ?_
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff, ← Complex.coe_smul, ← sub_smul]
    refine Matrix.PosSemidef.one.smul ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.2 (sub_nonneg.2 (by gcongr))
  obtain ⟨a, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (sub_nonneg.2 h)
  exact ⟨aᴴ, by rw [ha, conjTranspose_conjTranspose]; rfl⟩

end Matrix
