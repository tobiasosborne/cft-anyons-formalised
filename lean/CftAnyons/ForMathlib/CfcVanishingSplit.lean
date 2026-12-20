/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Functions of a normal operator that vanish at zero

If `φ` is continuous with `φ 0 = 0`, then `φ(X) = A X + R` with `R` as small as one likes. No
information on the spectrum of `X` is needed.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A continuous function of a normal operator that vanishes at `0` is a multiple of the operator up
to a small error in norm. -/
theorem exists_cfc_eq_mul_add_of_map_zero (X : H →L[ℂ] H) [IsStarNormal X] {φ : ℂ → ℂ}
    (hφ : Continuous φ) (hφ0 : φ 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A R : H →L[ℂ] H, cfc φ X = A * X + R ∧ ‖R‖ ≤ ε := by
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := 0)) ε hε
  simp only [hφ0, dist_zero_right] at hb
  let d : ℂ → ℝ := fun z ↦ max ‖z‖ δ
  have hd (z : ℂ) : 0 < d z := hδ.trans_le (le_max_right _ _)
  have hdc : Continuous d := continuous_norm.max continuous_const
  have hq : Continuous fun z ↦ (d z ^ 2)⁻¹ := (hdc.pow 2).inv₀ fun z ↦ (pow_pos (hd z) 2).ne'
  let u : ℂ → ℂ := fun z ↦ φ z * starRingEnd ℂ z * ((d z ^ 2)⁻¹ : ℝ)
  let r : ℂ → ℂ := fun z ↦ φ z * ((1 - ‖z‖ ^ 2 * (d z ^ 2)⁻¹ : ℝ) : ℂ)
  have hu : Continuous u :=
    (hφ.mul Complex.continuous_conj).mul (Complex.continuous_ofReal.comp hq)
  have hr : Continuous r := hφ.mul (Complex.continuous_ofReal.comp
    (continuous_const.sub ((continuous_norm.pow 2).mul hq)))
  have hsplit : φ = fun z ↦ u z * id z + r z := by
    funext z
    have : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [u, r, id]
    push_cast at this ⊢
    linear_combination (-φ z * ((d z : ℂ) ^ 2)⁻¹) * this
  refine ⟨cfc u X, cfc r X, ?_, norm_cfc_le hε.le fun z _ ↦ ?_⟩
  · conv_lhs => rw [hsplit]
    rw [cfc_add X (fun z ↦ u z * id z) r (hu.mul continuous_id).continuousOn hr.continuousOn,
      cfc_mul u id X hu.continuousOn continuous_id.continuousOn, cfc_id ℂ X]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt δ ‖z‖ with h | h
    · have : d z = ‖z‖ := max_eq_left h
      rw [this, mul_inv_cancel₀ (pow_pos (hδ.trans_le h) 2).ne', sub_self, abs_zero, mul_zero]
      exact hε.le
    · have h1 : ‖z‖ ^ 2 * (d z ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (pow_pos (hd z) 2)]
        exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
      have h2 : 0 ≤ ‖z‖ ^ 2 * (d z ^ 2)⁻¹ := by positivity
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hb h).le
      rw [abs_of_nonneg (by linarith)]
      linarith

end ContinuousLinearMap
