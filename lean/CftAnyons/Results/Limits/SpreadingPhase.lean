/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.SpreadingPhase.IntegralBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A finite spectrum with controlled return amplitudes -/

@[expose] public section

open MeasureTheory Set intervalIntegral

namespace CftAnyons

open SpreadingPhase

private theorem inv_continuousOn_interval {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ContinuousOn (fun x : ℝ ↦ x⁻¹) (uIcc u v) :=
  continuousOn_inv₀.mono fun _ hx ↦ (hu.trans_le ((uIcc_of_le huv ▸ hx).1)).ne'

private theorem phase_cell_error {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (t : ℝ) :
    ‖((∫ x in u..v, x⁻¹) : ℝ) • Complex.exp (Complex.I * t * u) -
      ∫ x in u..v, x⁻¹ • Complex.exp (Complex.I * t * x)‖ ≤
      (∫ x in u..v, x⁻¹) * (|t| * (v - u)) := by
  let f (x : ℝ) := Complex.exp (Complex.I * t * x)
  have hc : Continuous f := by fun_prop
  have hi := inv_continuousOn_interval hu huv
  change ‖(∫ x in u..v, x⁻¹) • f u - ∫ x in u..v, x⁻¹ • f x‖ ≤ _
  have hi₀ : IntervalIntegrable (fun x : ℝ ↦ x⁻¹ • f u) volume u v :=
    (hi.smul continuousOn_const).intervalIntegrable
  have hi₁ : IntervalIntegrable (fun x : ℝ ↦ x⁻¹ • f x) volume u v :=
    (hi.smul hc.continuousOn).intervalIntegrable
  rw [← intervalIntegral.integral_smul_const, ← integral_sub hi₀ hi₁,
    ← intervalIntegral.integral_mul_const]
  apply norm_integral_le_of_norm_le huv _ (hi.mul continuousOn_const).intervalIntegrable
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  have hxp := hu.trans hx.1
  have hdiff : ‖f x - f u‖ ≤ |t| * (x - u) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y _ ↦ (hasDerivAt_phase t y).hasDerivWithinAt)
      (fun y _ ↦ by simp [norm_phase, Complex.norm_real, Real.norm_eq_abs])
      x ⟨hx.1.le, hx.2⟩
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp), norm_sub_rev]
  change _ ≤ x⁻¹ * (|t| * (v - u))
  exact mul_le_mul_of_nonneg_left (hdiff.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) (abs_nonneg _))) (inv_nonneg.mpr hxp.le)

/-- An equally spaced spectrum with logarithmic cell masses gives the two spreading estimates.
`module: spreading-phase.phase` -/
theorem exists_spreading_phase (a b : ℝ) (ha : 0 < a) (hab : a < b) (d : ℕ) (hd : 1 ≤ d) :
    ∃ (lam w : Fin d → ℝ), (∀ r, a ≤ lam r ∧ lam r ≤ b) ∧ (∀ r, 0 < w r) ∧ ∑ r, w r = 1 ∧
      let φ : ℝ → ℂ := fun t ↦ ∑ r, (w r : ℂ) * Complex.exp (Complex.I * t * lam r)
      (∀ t ≠ 0, ‖φ t‖ ≤ |t| * (b - a) / d + 2 / (a * |t| * Real.log (b / a))) ∧
        ∀ t, |(φ t).im| ≤ |t| * (b - a) / d + 3 / Real.log (b / a) := by
  let h := (b - a) / (d : ℝ)
  let L := Real.log (b / a)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hd'
  have hL : 0 < L := Real.log_pos ((lt_div_iff₀ ha).2 (by simpa using hab))
  let x (j : ℕ) := a + (j : ℝ) * h
  have hx0 : x 0 = a := by simp [x]
  have hxd : x d = b := by dsimp [x, h]; field_simp; ring
  have hxstep (j : ℕ) : x (j + 1) = x j + h := by simp [x, Nat.cast_add]; ring
  have hxmono : Monotone x := fun i j hij ↦ by
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact add_le_add_right (mul_le_mul_of_nonneg_right hij' hh.le) a
  have hxa (j : ℕ) : a ≤ x j := hx0 ▸ hxmono (Nat.zero_le j)
  have hxp (j : ℕ) : 0 < x j := ha.trans_le (hxa j)
  have hxle (j : ℕ) : x j ≤ x (j + 1) := hxmono (Nat.le_succ j)
  let W (j : ℕ) := ∫ y in x j..x (j + 1), y⁻¹
  have hW (j : ℕ) : 0 < W j := by
    dsimp [W]
    rw [integral_inv_of_pos (hxp j) (hxp (j + 1))]
    exact Real.log_pos ((lt_div_iff₀ (hxp j)).2 (by rw [one_mul, hxstep]; linarith))
  have hsum : ∑ r : Fin d, W r = L := by
    rw [Fin.sum_univ_eq_sum_range W]
    change (∑ j ∈ Finset.range d, ∫ y in x j..x (j + 1), y⁻¹) = L
    rw [sum_integral_adjacent_intervals
      (fun j _ ↦ (inv_continuousOn_interval (hxp j) (hxle j)).intervalIntegrable),
      hx0, hxd, integral_inv_of_pos ha (ha.trans hab)]
  let w (r : Fin d) := W r / L
  refine ⟨fun r ↦ x r, w, fun r ↦ ⟨hxa r, hxd ▸ hxmono r.isLt.le⟩,
    fun r ↦ div_pos (hW r) hL, ?_, ?_⟩
  · simp [w, ← Finset.sum_div, hsum, hL.ne']
  let F (t : ℝ) := ∫ y in a..b, y⁻¹ • Complex.exp (Complex.I * t * y)
  let P (t : ℝ) := ∑ r : Fin d, W r • Complex.exp (Complex.I * t * x r)
  have hF (t : ℝ) :
      IntervalIntegrable (fun y : ℝ ↦ y⁻¹ • Complex.exp (Complex.I * t * y)) volume a b :=
    ((inv_continuousOn_interval ha hab.le).smul (by fun_prop)).intervalIntegrable
  have hdif (t : ℝ) : ‖P t - F t‖ ≤ L * (|t| * h) := by
    have hsplit : (∑ r : Fin d, ∫ y in x r..x (r + 1), y⁻¹ •
        Complex.exp (Complex.I * t * y)) = F t := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ∫ y in x j..x (j + 1), y⁻¹ •
        Complex.exp (Complex.I * t * y))]
      have hi (j : ℕ) : IntervalIntegrable (fun y : ℝ ↦ y⁻¹ •
          Complex.exp (Complex.I * t * y)) volume (x j) (x (j + 1)) :=
        ((inv_continuousOn_interval (hxp j) (hxle j)).smul (by fun_prop)).intervalIntegrable
      rw [sum_integral_adjacent_intervals (fun j _ ↦ hi j), hx0, hxd]
    change ‖(∑ r : Fin d, W r • Complex.exp (Complex.I * t * x r)) - F t‖ ≤ _
    rw [← hsplit, ← Finset.sum_sub_distrib, ← hsum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    have he := phase_cell_error (hxp r) (hxle r) t
    change ‖(∫ y in x r..x (r + 1), y⁻¹) • Complex.exp (Complex.I * t * x r) -
      ∫ y in x r..x (r + 1), y⁻¹ • Complex.exp (Complex.I * t * y)‖ ≤
      (∫ y in x r..x (r + 1), y⁻¹) * _
    simpa only [hxstep, add_sub_cancel_left] using he
  have hrepr (t : ℝ) : (∑ r : Fin d, (w r : ℂ) * Complex.exp (Complex.I * t * x r)) =
      (L⁻¹ : ℝ) • P t := by
    simp [P, w, div_eq_inv_mul, Finset.smul_sum, Complex.real_smul, mul_assoc]
  dsimp only
  simp_rw [hrepr]
  constructor
  · intro t ht
    have hnorm := norm_integral_phase ha hab.le ht
    have hP : ‖P t‖ ≤ L * (|t| * h) + 2 / (a * |t|) :=
      (norm_le_norm_sub_add (P t) (F t)).trans (add_le_add (hdif t) hnorm)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
    refine (mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hL.le)).trans_eq ?_
    dsimp [h, L] at *
    field_simp
  · intro t
    have hIm : (F t).im = ∫ y in a..b, y⁻¹ • Real.sin (t * y) := by
      change Complex.imCLM (F t) = _
      rw [← Complex.imCLM.intervalIntegral_comp_comm (hF t)]
      apply integral_congr
      intro y _
      change (y⁻¹ • Complex.exp (Complex.I * t * y)).im = _
      rw [show Complex.I * (t : ℂ) * y = ↑(t * y) * Complex.I by push_cast; ring]
      rw [Complex.smul_im, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add,
        smul_eq_mul]
    have hP : |(P t).im| ≤ L * (|t| * h) + 3 := by
      calc
        _ ≤ |(P t - F t).im| + |(F t).im| := by
          rw [Complex.sub_im]
          exact (congrArg abs (sub_add_cancel (P t).im (F t).im)).symm.le.trans (abs_add_le ..)
        _ ≤ _ := add_le_add ((Complex.abs_im_le_norm _).trans (hdif t))
          (hIm ▸ abs_integral_sin ha hab.le (t := t))
    rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    refine (mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hL.le)).trans_eq ?_
    dsimp [h, L] at *
    field_simp

end CftAnyons
