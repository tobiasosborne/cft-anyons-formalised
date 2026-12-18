/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RatioBank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The three real-label windows of the ratio bank -/

@[expose] public section

open scoped Real
open MeasureTheory Set

namespace CftAnyons.RatioBank

variable (d : RatioBank)

/-- The coarse window with fine output label `j + D`. `db: bank-windows` -/
noncomputable def windowPlus (j : ℝ) : ℝ :=
  Real.sin (d.angle j) * Real.cos (d.angle (j - 2 * d.a))

/-- The coarse window with fine output label `j - D`. `db: bank-windows` -/
noncomputable def windowMinus (j : ℝ) : ℝ :=
  d.windowPlus (j + 2 * d.a)

/-- The detail window, given by the product of the shifted lower and upper branch amplitudes.
`db: bank-windows` -/
noncomputable def windowDetail (q : ℝ) : ℂ :=
  (-Complex.exp (d.detailPhase (q + d.shift) * Complex.I) *
    Real.sin (d.angle (q + d.shift))) *
    (Complex.exp (d.detailPhase (q - d.shift) * Complex.I) *
      Real.cos (d.angle (q - d.shift)))

/-- The positive coarse branch vanishes at and below its left endpoint. `db: bank-windows` -/
theorem windowPlus_eq_zero_of_le {j : ℝ} (hj : j ≤ -d.width) : d.windowPlus j = 0 := by
  simp [windowPlus, d.angle_of_le hj]

/-- The positive coarse branch vanishes at and above its right endpoint. `db: bank-windows` -/
theorem windowPlus_eq_zero_of_ge {j : ℝ} (hj : 2 * d.a + d.width ≤ j) :
    d.windowPlus j = 0 := by
  simp [windowPlus, d.angle_of_ge (show d.width ≤ j - 2 * d.a by linarith)]

/-- The detail branch vanishes at and below its left endpoint. `db: bank-windows` -/
theorem windowDetail_eq_zero_of_le {q : ℝ} (hq : q ≤ -d.shift - d.width) :
    d.windowDetail q = 0 := by
  simp [windowDetail, d.angle_of_le (show q + d.shift ≤ -d.width by linarith)]

/-- The detail branch vanishes at and above its right endpoint. `db: bank-windows` -/
theorem windowDetail_eq_zero_of_ge {q : ℝ} (hq : d.shift + d.width ≤ q) :
    d.windowDetail q = 0 := by
  simp [windowDetail, d.angle_of_ge (show d.width ≤ q - d.shift by linarith)]

private theorem integrable_of_unit_bound {f : ℝ → ℂ} {a b : ℝ} (hf : Measurable f)
    (hs : Function.support f ⊆ Icc a b) (h : ∀ x, ‖f x‖ ≤ 1) : Integrable f := by
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  have hc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) :=
    integrableOn_const (measure_Icc_lt_top : volume (Icc a b) < ⊤).ne
  exact hc.mono' hf.aestronglyMeasurable (ae_of_all _ h)

/-- The positive coarse window is integrable for a measurable transition. `db: bank-windows` -/
theorem integrable_windowPlus (hG : Measurable d.G) :
    Integrable (fun j ↦ (d.windowPlus j : ℂ)) := by
  refine integrable_of_unit_bound (a := -d.width) (b := 2 * d.a + d.width) ?_ ?_ ?_
  · unfold windowPlus angle
    measurability
  · intro j hj
    by_contra hn
    simp only [mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · exact hj (by simp [d.windowPlus_eq_zero_of_le h.le])
    · exact hj (by simp [d.windowPlus_eq_zero_of_ge h.le])
  · intro j
    rw [Complex.norm_real, windowPlus, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans
      (Real.abs_cos_le_one _)

/-- The negative coarse window is integrable for a measurable transition. `db: bank-windows` -/
theorem integrable_windowMinus (hG : Measurable d.G) :
    Integrable (fun j ↦ (d.windowMinus j : ℂ)) :=
  (measurePreserving_add_right volume (2 * (d.a : ℝ))).integrable_comp_of_integrable
    (d.integrable_windowPlus hG)

/-- The detail window is integrable for a measurable transition. `db: bank-windows` -/
theorem integrable_windowDetail (hG : Measurable d.G) : Integrable d.windowDetail := by
  refine integrable_of_unit_bound (a := -d.shift - d.width) (b := d.shift + d.width) ?_ ?_ ?_
  · unfold windowDetail detailPhase angle
    measurability
  · intro q hq
    by_contra hn
    simp only [mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · exact hq (d.windowDetail_eq_zero_of_le h.le)
    · exact hq (d.windowDetail_eq_zero_of_ge h.le)
  · intro q
    simp only [windowDetail, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans
      (Real.abs_cos_le_one _)

end CftAnyons.RatioBank
