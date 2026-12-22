/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! # Change of variables for real linear fractional maps

The map `x ↦ (a x + b) / (c x + d)` with `a d - b c = 1` is a bijection between complements of null
sets, with derivative `1 / (c x + d)²`. Division by zero gives it the value `0` at its pole.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Real

variable {a b c d : ℝ}

/-- The denominator of a linear fractional map of determinant one vanishes only on a null set. -/
theorem ae_linearFractional_denom_ne_zero (h : a * d - b * c = 1) :
    ∀ᵐ x : ℝ, c * x + d ≠ 0 := by
  have hsub : {x : ℝ | ¬ c * x + d ≠ 0}.Subsingleton := by
    intro x hx y hy
    simp only [ne_eq, not_not, mem_ofPred_eq] at hx hy
    have hc : c ≠ 0 := by
      rintro rfl
      simp_all
    exact mul_left_cancel₀ hc (by linarith)
  exact hsub.measure_zero volume

/-- The denominator of the inverse linear fractional map at the image point. -/
theorem linearFractional_inv_denom (h : a * d - b * c = 1) {x : ℝ} (hx : c * x + d ≠ 0) :
    -c * ((a * x + b) / (c * x + d)) + a = (c * x + d)⁻¹ := by
  field_simp
  linarith

/-- The inverse linear fractional map undoes the map away from its pole. -/
theorem linearFractional_inv_apply (h : a * d - b * c = 1) {x : ℝ} (hx : c * x + d ≠ 0) :
    (d * ((a * x + b) / (c * x + d)) + -b) / (-c * ((a * x + b) / (c * x + d)) + a) = x := by
  rw [linearFractional_inv_denom h hx, div_inv_eq_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hx]
  linear_combination x * h

/-- Change of variables for a linear fractional map of determinant one. -/
theorem lintegral_linearFractional (h : a * d - b * c = 1) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal ((c * x + d) ^ 2)⁻¹ * F ((a * x + b) / (c * x + d)) = ∫⁻ y, F y := by
  let s : Set ℝ := {x | c * x + d ≠ 0}
  let t : Set ℝ := {y | -c * y + a ≠ 0}
  let f : ℝ → ℝ := fun x ↦ (a * x + b) / (c * x + d)
  have h' : d * a - -b * -c = 1 := by linarith
  have hs : MeasurableSet s := (isOpen_ne_fun (by fun_prop) (by fun_prop)).measurableSet
  have hinv : LeftInvOn (fun y ↦ (d * y + -b) / (-c * y + a)) f s := fun x hx ↦
    linearFractional_inv_apply h hx
  have himage : f '' s = t := by
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      change -c * f x + a ≠ 0
      rw [linearFractional_inv_denom h hx]
      exact inv_ne_zero hx
    · refine ⟨(d * y + -b) / (-c * y + a), ?_, ?_⟩
      · have := linearFractional_inv_denom h' hy
        rw [neg_neg] at this
        change c * _ + d ≠ 0
        rw [this]
        exact inv_ne_zero hy
      · simpa only [neg_neg] using linearFractional_inv_apply h' hy
  have hderiv (x : ℝ) (hx : x ∈ s) : HasDerivWithinAt f ((c * x + d) ^ 2)⁻¹ s x := by
    have hnum : HasDerivAt (fun x ↦ a * x + b) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const b
    have hden : HasDerivAt (fun x ↦ c * x + d) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).add_const d
    have hquot : HasDerivAt f ((a * (c * x + d) - (a * x + b) * c) / (c * x + d) ^ 2) x :=
      HasDerivAt.div hnum hden hx
    refine (hquot.congr_deriv ?_).hasDerivWithinAt
    rw [inv_eq_one_div]
    congr 1
    linear_combination h
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul hs hderiv hinv.injOn F
  rw [himage, Measure.restrict_eq_self_of_ae_mem (ae_linearFractional_denom_ne_zero h'),
    Measure.restrict_eq_self_of_ae_mem (ae_linearFractional_denom_ne_zero h)] at hcov
  rw [hcov]
  refine lintegral_congr fun x ↦ ?_
  rw [abs_of_nonneg (by positivity)]

/-- The preimage of a null set under a linear fractional map of determinant one is null. -/
theorem quasiMeasurePreserving_linearFractional (h : a * d - b * c = 1) :
    QuasiMeasurePreserving fun x : ℝ ↦ (a * x + b) / (c * x + d) := by
  have hm : Measurable fun x : ℝ ↦ (a * x + b) / (c * x + d) := by fun_prop
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hm hs, measure_eq_zero_iff_ae_notMem]
  have hzero := lintegral_linearFractional h (s.indicator 1)
  have hF : Measurable fun x : ℝ ↦
      ENNReal.ofReal ((c * x + d) ^ 2)⁻¹ * s.indicator 1 ((a * x + b) / (c * x + d)) :=
    (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal ((c * x + d) ^ 2)⁻¹).mul
      ((measurable_one.indicator hs).comp hm)
  rw [lintegral_indicator_one hs, hs0, lintegral_eq_zero_iff hF] at hzero
  filter_upwards [hzero, ae_linearFractional_denom_ne_zero h] with x hx hne hmem
  have hpos : 0 < ((c * x + d) ^ 2)⁻¹ := by positivity
  simp [indicator_of_mem (show _ ∈ s from hmem), hpos.not_ge] at hx

end Real
