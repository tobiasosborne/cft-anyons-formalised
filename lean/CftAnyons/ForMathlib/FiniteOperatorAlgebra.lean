/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CfcFiniteSpectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Functional calculus and quadratic forms for finite operator algebras -/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- A finite-dimensional star subalgebra contains the real functional calculus of its elements. -/
theorem StarSubalgebra.cfc_mem_of_finiteDimensional (D : StarSubalgebra ℂ (K →L[ℂ] K))
    (f : ℝ → ℝ) {a : K →L[ℂ] K} (ha : a ∈ D) : cfc f a ∈ D := by
  let : IsClosed (D : Set (K →L[ℂ] K)) := D.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  exact cfc_mem f ha

/-- A finite-dimensional star subalgebra contains the positive square roots of its elements. -/
theorem StarSubalgebra.sqrt_mem_of_finiteDimensional (D : StarSubalgebra ℂ (K →L[ℂ] K))
    {a : K →L[ℂ] K} (ha : a ∈ D) (ha₀ : 0 ≤ a) : CFC.sqrt a ∈ D := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ ha₀]
  exact D.cfc_mem_of_finiteDimensional _ ha

/-- The real spectrum of a finite-dimensional operator is finite. -/
theorem ContinuousLinearMap.finite_real_spectrum (Y : K →L[ℂ] K) :
    (spectrum ℝ Y).Finite := by
  rw [← spectrum.preimage_algebraMap ℂ]
  exact Y.finite_spectrum.preimage (FaithfulSMul.algebraMap_injective ℝ ℂ).injOn

/-- The positive part of a self-adjoint operator in a finite-dimensional star subalgebra
is its product with an effect in the same subalgebra. -/
theorem StarSubalgebra.exists_effect_mul_eq_positivePart (D : StarSubalgebra ℂ (K →L[ℂ] K))
    {Y : K →L[ℂ] K} (hY : Y ∈ D) (hs : IsSelfAdjoint Y) :
    ∃ P : K →L[ℂ] K, P ∈ D ∧ 0 ≤ P ∧ P ≤ 1 ∧ 0 ≤ Y * P ∧ Y ≤ Y * P := by
  let f (t : ℝ) : ℝ := if 0 < t then 1 else 0
  have hf : ContinuousOn f (spectrum ℝ Y) := Y.finite_real_spectrum.continuousOn f
  let P := cfc f Y
  have hp : Y * P = cfc (fun t : ℝ ↦ max t 0) Y := by
    change Y * cfc f Y = _
    nth_rw 1 [← cfc_id' ℝ Y hs]
    rw [← cfc_mul (fun t : ℝ ↦ t) f Y continuous_id.continuousOn hf]
    apply cfc_congr
    intro t _
    by_cases ht : 0 < t
    · simp [f, ht, max_eq_left ht.le]
    · simp [f, ht, max_eq_right (le_of_not_gt ht)]
  refine ⟨P, D.cfc_mem_of_finiteDimensional f hY, cfc_nonneg (fun t _ ↦ ?_),
    cfc_le_one f Y (fun t _ ↦ ?_), ?_, ?_⟩
  · simp [f]; split <;> norm_num
  · simp [f]; split <;> norm_num
  · rw [hp]
    exact cfc_nonneg fun _ _ ↦ le_max_right _ _
  · rw [hp]
    nth_rw 1 [← cfc_id' ℝ Y hs]
    exact (cfc_le_iff (fun t : ℝ ↦ t) (fun t ↦ max t 0) Y continuous_id.continuousOn
      (continuous_id.max continuous_const).continuousOn hs).mpr fun _ _ ↦ le_max_left _ _

namespace ContinuousLinearMap

variable {ι : Type*} [Fintype ι]

/-- The order bound on a sum of squares is equivalent to the pointwise squared norm bound. -/
theorem sum_star_mul_self_le_smul_one_iff (A : ι → K →L[ℂ] K) (L : ℝ) :
    ∑ j, star (A j) * A j ≤ (L : ℂ) • 1 ↔ ∀ x, ∑ j, ‖A j x‖ ^ 2 ≤ L * ‖x‖ ^ 2 := by
  classical
  rw [le_def, isPositive_iff']
  have hs : IsSelfAdjoint ((L : ℂ) • (1 : K →L[ℂ] K) - ∑ j, star (A j) * A j) :=
    (by simp [isSelfAdjoint_iff, star_smul, star_sum])
  rw [and_iff_right hs]
  have hsq (j : ι) (x : K) :
      ⟪(star (A j) * A j) x, x⟫_ℂ = (↑(‖A j x‖ ^ 2) : ℂ) := by
    change ⟪(A j).adjoint (A j x), x⟫_ℂ = _
    rw [adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  refine forall_congr' fun x ↦ ?_
  simp only [sub_apply, inner_sub_left, smul_apply, one_apply_eq_self,
    inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, sum_apply, sum_inner, hsq,
    ← Complex.ofReal_sum]
  change (0 : ℂ) ≤ (L : ℂ) * (‖x‖ : ℂ) ^ 2 - (↑(∑ j, ‖A j x‖ ^ 2) : ℂ) ↔ _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.zero_le_real, sub_nonneg]

end ContinuousLinearMap
