/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Integral estimates for the spreading phase -/

@[expose] public section

open MeasureTheory Set intervalIntegral

namespace CftAnyons.SpreadingPhase

/-- Derivative of the phase in `module: spreading-phase.phase`. -/
theorem hasDerivAt_phase (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * t * y))
      (Complex.exp (Complex.I * t * x) * (Complex.I * t)) x := by
  simpa using
    (Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * t)).cexp

/-- The oscillatory factor in `module: spreading-phase.phase` has norm one. -/
theorem norm_phase (t x : ℝ) : ‖Complex.exp (Complex.I * t * x)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

private theorem norm_integral_inv_smul_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) {g f : ℝ → E}
    (hg : ∀ x, HasDerivAt g (f x) x) (hf : Continuous f) (hbound : ∀ x, ‖g x‖ ≤ C) :
    ‖∫ x in a..b, x⁻¹ • f x‖ ≤ 2 * C / a := by
  have hxpos : ∀ x ∈ uIcc a b, 0 < x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹ ^ 2) (uIcc a b) :=
    (continuousOn_inv₀.mono fun x hx ↦ hxpos x hx |>.ne').pow 2
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x⁻¹ ^ 2)) x := by
    intro x hx
    simpa [inv_pow] using hasDerivAt_inv (hxpos x hx).ne'
  have hmass : (∫ x in a..b, x⁻¹ ^ 2) = a⁻¹ - b⁻¹ := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ -x⁻¹)
      (fun x hx ↦ by
        change HasDerivAt (-(fun y : ℝ ↦ y⁻¹)) _ x
        simpa only [neg_neg] using (hderiv x hx).neg) hcont.intervalIntegrable]
    ring
  have hparts := integral_smul_deriv_eq_deriv_smul hderiv (fun x _ ↦ hg x)
    hcont.neg.intervalIntegrable (hf.intervalIntegrable a b)
  have hi : ‖∫ x in a..b, (-(x⁻¹ ^ 2) : ℝ) • g x‖ ≤ (a⁻¹ - b⁻¹) * C := by
    rw [← hmass, ← intervalIntegral.integral_mul_const]
    apply norm_integral_le_of_norm_le hab
    · exact Filter.Eventually.of_forall fun x _ ↦ by
        rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x⁻¹ : ℝ))]
        exact mul_le_mul_of_nonneg_left (hbound x) (sq_nonneg x⁻¹)
    · exact (hcont.mul continuousOn_const).intervalIntegrable
  rw [hparts]
  calc
    _ ≤ ‖b⁻¹ • g b - a⁻¹ • g a‖ + ‖∫ x in a..b, (-(x⁻¹ ^ 2) : ℝ) • g x‖ :=
      norm_sub_le _ _
    _ ≤ b⁻¹ * C + a⁻¹ * C + (a⁻¹ - b⁻¹) * C := by
      refine add_le_add ((norm_sub_le _ _).trans ?_) hi
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
        abs_of_pos (inv_pos.mpr (ha.trans_le hab))]
      exact add_le_add (mul_le_mul_of_nonneg_left (hbound b) (inv_nonneg.mpr (ha.le.trans hab)))
        (mul_le_mul_of_nonneg_left (hbound a) (by positivity))
    _ = _ := by ring

/-- The nonzero-time oscillatory integral bound in `module: spreading-phase.phase`. -/
theorem norm_integral_phase {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ≠ 0) :
    ‖∫ x in a..b, x⁻¹ • Complex.exp (Complex.I * t * x)‖ ≤ 2 / (a * |t|) := by
  have hz : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have hg (x : ℝ) := (hasDerivAt_phase t x).div_const (Complex.I * t)
  have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * t * y) /
      (Complex.I * t)) (Complex.exp (Complex.I * t * x)) x := by
    simpa [hz] using hg x
  have hb (x : ℝ) : ‖Complex.exp (Complex.I * t * x) / (Complex.I * t)‖ ≤ 1 / |t| := by
    simp [norm_phase, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 2 * (1 / |t|) / a := norm_integral_inv_smul_deriv ha hab hderiv (by fun_prop) hb
    _ = _ := by ring

/-- The imaginary-part integral bound in `module: spreading-phase.phase`. -/
theorem abs_integral_sin {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ x in a..b, x⁻¹ • Real.sin (t * x)| ≤ 3 := by
  by_cases ht : t = 0
  · simp [ht]
  let c := max a (min b (1 / |t|))
  have hac : a ≤ c := le_max_left _ _
  have hcb : c ≤ b := max_le hab (min_le_left _ _)
  have hc : 0 < c := ha.trans_le hac
  have hint {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
      IntervalIntegrable (fun x : ℝ ↦ x⁻¹ • Real.sin (t * x)) volume u v := by
    refine (ContinuousOn.smul (f := fun x : ℝ ↦ x⁻¹)
      (g := fun x : ℝ ↦ Real.sin (t * x)) ?_ (by fun_prop)).intervalIntegrable
    refine continuousOn_inv₀.mono fun x hx ↦ ?_
    rw [uIcc_of_le huv] at hx
    exact (hu.trans_le hx.1).ne'
  have hleft : |∫ x in a..c, x⁻¹ • Real.sin (t * x)| ≤ 1 := by
    rcases hac.eq_or_lt with he | hlt
    · simp [← he]
    have hcut : c ≤ 1 / |t| := by
      have h : a < min b (1 / |t|) := by simpa [c, lt_max_iff] using hlt
      exact max_le (h.le.trans (min_le_right _ _)) (min_le_right _ _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := |t|) fun x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le hac] at hx
      have hxp := ha.trans hx.1
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp)]
      calc
        _ ≤ x⁻¹ * |t * x| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
        _ = |t| := by rw [abs_mul, abs_of_pos hxp, mul_comm |t|, ← mul_assoc,
                           inv_mul_cancel₀ hxp.ne', one_mul]
    · rw [abs_of_nonneg (sub_nonneg.mpr hac)]
      calc
        _ ≤ |t| * c := by gcongr; linarith
        _ ≤ |t| * (1 / |t|) := by gcongr
        _ = 1 := by simp [abs_ne_zero.mpr ht]
  have hright : |∫ x in c..b, x⁻¹ • Real.sin (t * x)| ≤ 2 := by
    rcases hcb.eq_or_lt with he | hlt
    · simp [he]
    have hcut : 1 / |t| ≤ c := by
      have hb' : 1 / |t| ≤ b := by
        by_contra! h
        have hbc : b ≤ c := by
          change b ≤ max a (min b (1 / |t|))
          rw [min_eq_left h.le]
          exact le_max_right a b
        exact hlt.not_ge hbc
      change 1 / |t| ≤ max a (min b (1 / |t|))
      rw [min_eq_right hb']
      exact le_max_right _ _
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ -Real.cos (t * y) / t) (Real.sin (t * x)) x := by
      simpa [ht] using
        (((Real.hasDerivAt_cos (t * x)).comp x ((hasDerivAt_id x).const_mul t)).neg.div_const t)
    have hbnd (x : ℝ) : ‖-Real.cos (t * x) / t‖ ≤ 1 / |t| := by
      simpa [norm_div, Real.norm_eq_abs] using
        div_le_div_of_nonneg_right (Real.abs_cos_le_one (t * x)) (abs_nonneg t)
    rw [← Real.norm_eq_abs]
    exact (norm_integral_inv_smul_deriv hc hcb hd (by fun_prop) hbnd).trans
      ((div_le_iff₀ hc).2 (by linarith))
  rw [← integral_add_adjacent_intervals (hint ha hac) (hint hc hcb)]
  exact (abs_add_le ..).trans (by linarith)

end CftAnyons.SpreadingPhase
