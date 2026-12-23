/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The integral of `1 / cosh`, and the modulus of `sinh`

## Main results

* `Real.integral_inv_cosh`: the integral of `1 / cosh` over the real line is `π`.
* `Complex.normSq_sinh`: `|sinh z| ^ 2 = sinh (Re z) ^ 2 + sin (Im z) ^ 2`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Real

private theorem hasDerivAt_arctan_sinh (x : ℝ) :
    HasDerivAt (fun x ↦ arctan (sinh x)) (cosh x)⁻¹ x := by
  convert (hasDerivAt_sinh x).arctan using 1
  rw [add_comm, ← cosh_sq]
  field_simp [(cosh_pos x).ne']

private theorem tendsto_sinh_atTop : Tendsto sinh atTop atTop :=
  sinhOrderIso.tendsto_atTop

private theorem tendsto_sinh_atBot : Tendsto sinh atBot atBot :=
  sinhOrderIso.tendsto_atBot

private theorem tendsto_arctan_sinh_atTop :
    Tendsto (fun x ↦ arctan (sinh x)) atTop (𝓝 (π / 2)) :=
  (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp tendsto_sinh_atTop

private theorem tendsto_arctan_sinh_atBot :
    Tendsto (fun x ↦ arctan (sinh x)) atBot (𝓝 (-(π / 2))) :=
  (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp tendsto_sinh_atBot

/-- The function `1 / cosh` is integrable on the real line. -/
theorem integrable_inv_cosh : Integrable fun x : ℝ ↦ (cosh x)⁻¹ := by
  have hc : Continuous fun x : ℝ ↦ (cosh x)⁻¹ := continuous_cosh.inv₀ fun x ↦ (cosh_pos x).ne'
  refine integrable_of_intervalIntegral_norm_tendsto (l := atTop) (a := fun x : ℝ ↦ -x)
    (b := fun x ↦ x) (π / 2 - -(π / 2)) (fun x ↦ hc.integrableOn_Ioc) tendsto_neg_atTop_atBot
    tendsto_id ?_
  refine (tendsto_arctan_sinh_atTop.sub
    (tendsto_arctan_sinh_atBot.comp tendsto_neg_atTop_atBot)).congr fun x ↦ ?_
  simp only [norm_inv, norm_of_nonneg (cosh_pos _).le]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_arctan_sinh y)
    (hc.intervalIntegrable _ _)).symm

/-- The integral of `1 / cosh` over the real line is `π`. -/
theorem integral_inv_cosh : ∫ x : ℝ, (cosh x)⁻¹ = π := by
  rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_arctan_sinh integrable_inv_cosh
    tendsto_arctan_sinh_atBot tendsto_arctan_sinh_atTop]
  ring

end Real

namespace Complex

/-- The square of the modulus of `sinh z` is `sinh (Re z) ^ 2 + sin (Im z) ^ 2`. -/
theorem normSq_sinh (z : ℂ) : normSq (sinh z) = Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
  have h : sinh z = (Real.sinh z.re * Real.cos z.im : ℝ) +
      (Real.cosh z.re * Real.sin z.im : ℝ) * I := by
    conv_lhs => rw [← re_add_im z, sinh_add, sinh_mul_I, cosh_mul_I]
    push_cast
    ring
  rw [h, normSq_add_mul_I]
  linear_combination Real.sin z.im ^ 2 * Real.cosh_sq z.re +
    Real.sinh z.re ^ 2 * Real.sin_sq_add_cos_sq z.im

/-- The modulus of `sinh z` is at least `|sinh (Re z)|`. -/
theorem abs_sinh_re_le_norm_sinh (z : ℂ) : |Real.sinh z.re| ≤ ‖sinh z‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← normSq_eq_norm_sq, normSq_sinh]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- In the strip `|Im z| < π` the only zero of `sinh` is `0`. -/
theorem sinh_ne_zero_of_abs_im_lt {z : ℂ} (hz : z ≠ 0) (him : |z.im| < Real.pi) : sinh z ≠ 0 := by
  intro h
  have h2 := normSq_sinh z
  rw [h, map_zero] at h2
  obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h2.symm
  rw [sq_eq_zero_iff, Real.sinh_eq_zero] at h3
  rw [sq_eq_zero_iff, Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 him).1 (abs_lt.1 him).2] at h4
  exact hz (Complex.ext h3 h4)

end Complex
