/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CftAnyons.ForMathlib.HolomorphicAcrossRealLine
import CftAnyons.ForMathlib.HyperbolicIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Two bounded holomorphic functions that agree on the real line

Functions on the strips above and below the real line with the same boundary values there are one
holomorphic function. Its value at `0` is an average over the two outer lines. -/

@[expose] public section

namespace CftAnyons

open Complex Filter MeasureTheory Set Topology
open scoped Interval

/-- The closed strip `|Im z| ≤ π / 2`. -/
private abbrev closedStrip : Set ℂ := {z | |z.im| ≤ Real.pi / 2}

/-- The open strip `|Im z| < π / 2`. -/
private abbrev openStrip : Set ℂ := {z | |z.im| < Real.pi / 2}

/-- The quotient `(H z - H 0) / sinh z`, continued to `z = 0`. -/
private noncomputable def sinhQuot (H : ℂ → ℂ) (z : ℂ) : ℂ := dslope H 0 z / dslope sinh 0 z

private theorem isOpen_openStrip : IsOpen openStrip :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

private theorem openStrip_subset : openStrip ⊆ closedStrip := fun z (hz : |z.im| < _) ↦ hz.le

private theorem zero_mem_closedStrip : (0 : ℂ) ∈ closedStrip := by
  rw [mem_ofPred_eq, zero_im, abs_zero]
  exact Real.pi_div_two_pos.le

private theorem dslope_sinh_ne_zero {z : ℂ} (hz : z ∈ closedStrip) : dslope sinh 0 z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  · rw [dslope_of_ne _ h0, slope_def_field, sinh_zero, sub_zero, sub_zero]
    exact div_ne_zero (sinh_ne_zero_of_abs_im_lt h0
      (lt_of_le_of_lt hz (half_lt_self Real.pi_pos))) h0

private theorem sinhQuot_of_ne (H : ℂ → ℂ) {z : ℂ} (h0 : z ≠ 0) :
    sinhQuot H z = (H z - H 0) / sinh z := by
  rw [sinhQuot, dslope_of_ne _ h0, dslope_of_ne _ h0, slope_def_field, slope_def_field, sinh_zero,
    sub_zero, sub_zero, div_div_div_cancel_right₀ h0]

private theorem openStrip_mem_nhds : openStrip ∈ 𝓝 (0 : ℂ) :=
  isOpen_openStrip.mem_nhds (by simp [Real.pi_pos])

private theorem differentiableOn_sinhQuot {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H openStrip) :
    DifferentiableOn ℂ (sinhQuot H) openStrip :=
  ((differentiableOn_dslope openStrip_mem_nhds).2 hd).div
    ((differentiableOn_dslope openStrip_mem_nhds).2 differentiable_sinh.differentiableOn)
    fun _ hz ↦ dslope_sinh_ne_zero (openStrip_subset hz)

private theorem continuousOn_sinhQuot {H : ℂ → ℂ} (hc : ContinuousOn H closedStrip)
    (hd : DifferentiableOn ℂ H openStrip) : ContinuousOn (sinhQuot H) closedStrip := by
  have hn : closedStrip ∈ 𝓝 (0 : ℂ) := mem_of_superset openStrip_mem_nhds openStrip_subset
  exact ((continuousOn_dslope hn).2 ⟨hc, hd.differentiableAt openStrip_mem_nhds⟩).div
    ((continuousOn_dslope hn).2 ⟨continuous_sinh.continuousOn, differentiable_sinh 0⟩)
    fun _ hz ↦ dslope_sinh_ne_zero hz

private theorem norm_sinhQuot_le {H : ℂ → ℂ} {C : ℝ} (hC : ∀ z ∈ closedStrip, ‖H z‖ ≤ C) {z : ℂ}
    (hz : z ∈ closedStrip) {R : ℝ} (hR : 0 < R) (hzR : |z.re| = R) :
    ‖sinhQuot H z‖ ≤ 2 * C / Real.sinh R := by
  have h0 : z ≠ 0 := by
    rintro rfl
    simp [hR.ne] at hzR
  have hs : Real.sinh R ≤ ‖sinh z‖ := by
    rw [← hzR, ← Real.abs_sinh]
    exact abs_sinh_re_le_norm_sinh z
  rw [sinhQuot_of_ne H h0, norm_div]
  have hC0 : ‖H 0‖ ≤ C := hC 0 zero_mem_closedStrip
  refine div_le_div₀ (by linarith [norm_nonneg (H 0)]) ?_ (Real.sinh_pos_iff.2 hR) hs
  linarith [norm_sub_le (H z) (H 0), hC z hz]

/-- The integrand that Cauchy's theorem gives on the two outer lines. -/
private noncomputable def outer (H : ℂ → ℂ) (t : ℝ) : ℂ :=
  (Real.cosh t)⁻¹ • (H (t + (Real.pi / 2 : ℝ) * I) + H (t - (Real.pi / 2 : ℝ) * I) - 2 * H 0)

private theorem sinhQuot_sub_eq (H : ℂ → ℂ) (t : ℝ) :
    sinhQuot H (t + (-(Real.pi / 2) : ℝ) * I) - sinhQuot H (t + (Real.pi / 2 : ℝ) * I) =
      I * outer H t := by
  have hp : (t + (Real.pi / 2 : ℝ) * I : ℂ) ≠ 0 := fun h ↦ by
    simpa [Real.pi_ne_zero] using congrArg im h
  have hm : (t + (-(Real.pi / 2) : ℝ) * I : ℂ) ≠ 0 := fun h ↦ by
    simpa [Real.pi_ne_zero] using congrArg im h
  have hsp : sinh (t + (Real.pi / 2 : ℝ) * I) = cosh t * I := by
    rw [sinh_add, sinh_mul_I, cosh_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp
  have hsm : sinh (t + (-(Real.pi / 2) : ℝ) * I) = -(cosh t * I) := by
    rw [sinh_add, sinh_mul_I, cosh_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp
  have hc : cosh (t : ℂ) ≠ 0 := by
    rw [← ofReal_cosh]
    exact_mod_cast (Real.cosh_pos t).ne'
  have he : (t + (-(Real.pi / 2) : ℝ) * I : ℂ) = t - (Real.pi / 2 : ℝ) * I := by
    push_cast
    ring
  rw [sinhQuot_of_ne H hp, sinhQuot_of_ne H hm, hsp, hsm, he, outer, real_smul, ofReal_inv,
    ofReal_cosh]
  field_simp
  rw [I_sq]
  ring

private theorem continuousOn_line {H : ℂ → ℂ} (hc : ContinuousOn H closedStrip) {a : ℝ}
    (ha : |a| ≤ Real.pi / 2) : Continuous fun t : ℝ ↦ H (t + a * I) :=
  hc.comp_continuous (by fun_prop) fun t ↦ by simpa using ha

private theorem continuous_outer {H : ℂ → ℂ} (hc : ContinuousOn H closedStrip) :
    Continuous (outer H) := by
  have hpi : |Real.pi / 2| = Real.pi / 2 := abs_of_pos Real.pi_div_two_pos
  have h1 := continuousOn_line hc hpi.le
  have h2 := continuousOn_line hc ((abs_neg _).trans hpi).le
  have h2' : Continuous fun t : ℝ ↦ H (t - (Real.pi / 2 : ℝ) * I) := by
    refine h2.congr fun t ↦ congrArg H ?_
    push_cast
    ring
  exact (Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').smul
    ((h1.add h2').sub continuous_const)

private theorem mem_closedStrip_line (t : ℝ) :
    (t + (Real.pi / 2 : ℝ) * I : ℂ) ∈ closedStrip ∧
      (t - (Real.pi / 2 : ℝ) * I : ℂ) ∈ closedStrip := by
  simp [abs_of_pos Real.pi_div_two_pos]

private theorem integrable_outer {H : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn H closedStrip)
    (hC : ∀ z ∈ closedStrip, ‖H z‖ ≤ C) : Integrable (outer H) := by
  refine (Real.integrable_inv_cosh.mul_const (4 * C)).mono'
    (continuous_outer hc).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [outer, norm_smul, norm_inv, Real.norm_of_nonneg (Real.cosh_pos t).le]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.cosh_pos t).le)
  have h0 : ‖2 * H 0‖ ≤ 2 * C := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith [hC 0 zero_mem_closedStrip]
  linarith [norm_sub_le (H (t + (Real.pi / 2 : ℝ) * I) + H (t - (Real.pi / 2 : ℝ) * I)) (2 * H 0),
    norm_add_le (H (t + (Real.pi / 2 : ℝ) * I)) (H (t - (Real.pi / 2 : ℝ) * I)),
    hC _ (mem_closedStrip_line t).1, hC _ (mem_closedStrip_line t).2]

/-- Cauchy's theorem on the rectangle `|Re z| ≤ R`, `|Im z| ≤ π / 2`: the outer lines contribute as
little as the two short sides. -/
private theorem norm_integral_outer_le {H : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn H closedStrip)
    (hd : DifferentiableOn ℂ H openStrip) (hC : ∀ z ∈ closedStrip, ‖H z‖ ≤ C) {R : ℝ}
    (hR : 0 < R) :
    ‖∫ t in -R..R, outer H t‖ ≤ 4 * Real.pi * C / Real.sinh R := by
  have hpi := Real.pi_div_two_pos
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith
  have hqc := continuousOn_sinhQuot hc hd
  have hcauchy := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn (sinhQuot H)
    (⟨-R, -(Real.pi / 2)⟩ : ℂ) ⟨R, Real.pi / 2⟩
    (hqc.mono fun z hz ↦ abs_le.2 (by simpa [uIcc_of_le hle] using hz.2))
    ((differentiableOn_sinhQuot hd).mono fun z hz ↦ abs_lt.2 (by simpa [hle] using hz.2))
  have hside : ∀ a : ℝ, |a| = R →
      ‖∫ y in -(Real.pi / 2)..Real.pi / 2, sinhQuot H (a + y * I)‖ ≤
        2 * C / Real.sinh R * Real.pi := by
    intro a ha
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * C / Real.sinh R)
      fun y hy ↦ ?_).trans_eq ?_
    · rw [uIoc_of_le hle] at hy
      exact norm_sinhQuot_le hC (by simpa using abs_le.2 ⟨hy.1.le, hy.2⟩) hR (by simpa using ha)
    · rw [sub_neg_eq_add, add_halves, abs_of_pos Real.pi_pos]
  have habs : |Real.pi / 2| = Real.pi / 2 := abs_of_pos hpi
  have hint : (∫ t in -R..R, sinhQuot H (t + (-(Real.pi / 2) : ℝ) * I)) -
      (∫ t in -R..R, sinhQuot H (t + (Real.pi / 2 : ℝ) * I)) = I * ∫ t in -R..R, outer H t := by
    rw [← intervalIntegral.integral_sub
      ((continuousOn_line hqc ((abs_neg _).trans habs).le).intervalIntegrable _ _)
      ((continuousOn_line hqc habs.le).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ sinhQuot_sub_eq H t
  simp only at hcauchy
  rw [hint, smul_eq_mul, smul_eq_mul, ← mul_add, ← mul_sub, mul_eq_zero, or_iff_right I_ne_zero,
    add_sub_assoc, add_eq_zero_iff_eq_neg] at hcauchy
  rw [hcauchy, norm_neg]
  refine (norm_sub_le _ _).trans ((add_le_add (hside R (abs_of_pos hR))
    (hside (-R) ((abs_neg R).trans (abs_of_pos hR)))).trans_eq ?_)
  ring

/-- The average over the two outer lines, for one function on the strip `|Im z| ≤ π / 2`. -/
private theorem eq_integral_of_strip {H : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn H closedStrip)
    (hd : DifferentiableOn ℂ H openStrip) (hC : ∀ z ∈ closedStrip, ‖H z‖ ≤ C) :
    H 0 = ∫ t : ℝ, ((2 * Real.pi * Real.cosh t)⁻¹ : ℝ) •
      (H (t + (Real.pi / 2 : ℝ) * I) + H (t - (Real.pi / 2 : ℝ) * I)) := by
  have hi := integrable_outer hc hC
  have h0 : ∫ t, outer H t = 0 := by
    refine tendsto_nhds_unique
      (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
      (squeeze_zero_norm' (a := fun R ↦ 4 * Real.pi * C / Real.sinh R) ?_
        (Real.sinhOrderIso.tendsto_atTop.const_div_atTop _))
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact norm_integral_outer_le hc hd hC hR
  have h1 : ∫ t : ℝ, (Real.cosh t)⁻¹ • H 0 = Real.pi • H 0 := by
    rw [integral_smul_const, Real.integral_inv_cosh]
  have h2 : ∀ t : ℝ, ((2 * Real.pi * Real.cosh t)⁻¹ : ℝ) •
      (H (t + (Real.pi / 2 : ℝ) * I) + H (t - (Real.pi / 2 : ℝ) * I)) =
      (2 * Real.pi)⁻¹ • outer H t + Real.pi⁻¹ • (Real.cosh t)⁻¹ • H 0 := by
    intro t
    simp only [outer, real_smul]
    push_cast
    ring
  simp only [h2]
  have h3 : Integrable fun t : ℝ ↦ Real.pi⁻¹ • (Real.cosh t)⁻¹ • H 0 :=
    (Real.integrable_inv_cosh.smul_const _).fun_smul _
  rw [integral_add (hi.fun_smul _) h3, integral_smul,
    integral_smul, h0, h1, smul_zero, zero_add, inv_smul_smul₀ Real.pi_ne_zero]

/-- If a bounded holomorphic function on the strip `0 < Im z < π / 2` and one on the strip
`-π / 2 < Im z < 0` have the same boundary values on the real line, then the common value at `0` is
the average of the values on the two outer lines with the weight `1 / (2 π cosh t)`.
`module: two-sided-strip.average` -/
theorem eq_integral_of_eq_on_real {F G : ℂ → ℂ} {C : ℝ}
    (hF : DiffContOnCl ℂ F {z | 0 < z.im ∧ z.im < Real.pi / 2})
    (hG : DiffContOnCl ℂ G {z | -(Real.pi / 2) < z.im ∧ z.im < 0})
    (hFC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ Real.pi / 2 → ‖F z‖ ≤ C)
    (hGC : ∀ z : ℂ, -(Real.pi / 2) ≤ z.im → z.im ≤ 0 → ‖G z‖ ≤ C)
    (h : ∀ t : ℝ, F t = G t) :
    F 0 = ∫ t : ℝ, ((2 * Real.pi * Real.cosh t)⁻¹ : ℝ) •
      (F (t + (Real.pi / 2 : ℝ) * Complex.I) + G (t - (Real.pi / 2 : ℝ) * Complex.I)) := by
  have hpi := Real.pi_div_two_pos
  have hFs := closure_preimage_im (Ioo 0 (Real.pi / 2))
  have hGs := closure_preimage_im (Ioo (-(Real.pi / 2)) 0)
  rw [closure_Ioo hpi.ne] at hFs
  rw [closure_Ioo (neg_lt_zero.2 hpi).ne] at hGs
  have hFc := hF.continuousOn.mono hFs.ge
  have hGc := hG.continuousOn.mono hGs.ge
  have hc : ContinuousOn (fun z ↦ if 0 ≤ z.im then F z else G z) closedStrip :=
    continuousOn_ite_im (hFc.mono fun z hz ↦ ⟨hz.2, (abs_le.1 hz.1).2⟩)
      (hGc.mono fun z hz ↦ ⟨(abs_le.1 hz.1).1, hz.2⟩) fun t _ ↦ h t
  have hd : DifferentiableOn ℂ (fun z ↦ if 0 ≤ z.im then F z else G z) openStrip :=
    differentiableOn_ite_im isOpen_openStrip
      (hFc.mono fun z hz ↦ ⟨hz.2, (abs_lt.1 hz.1).2.le⟩)
      (hF.differentiableOn.mono fun z hz ↦ ⟨hz.2, (abs_lt.1 hz.1).2⟩)
      (hGc.mono fun z hz ↦ ⟨(abs_lt.1 hz.1).1.le, hz.2⟩)
      (hG.differentiableOn.mono fun z hz ↦ ⟨(abs_lt.1 hz.1).1, hz.2⟩) fun t _ ↦ h t
  have key := eq_integral_of_strip hc hd (C := C) fun z hz ↦ by
    split_ifs with h0
    · exact hFC z h0 (abs_le.1 hz).2
    · exact hGC z (abs_le.1 hz).1 (not_le.1 h0).le
  simpa [hpi.le, hpi.not_ge] using key

/-- A bounded holomorphic function on the upper half-plane with real boundary values is constant.
`module: two-sided-strip.constant` -/
theorem eq_of_im_eq_zero_on_real {f : ℂ → ℂ} {C : ℝ}
    (hf : DiffContOnCl ℂ f {z | 0 < z.im}) (hC : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ C)
    (h : ∀ t : ℝ, (f t).im = 0) (z : ℂ) (hz : 0 ≤ z.im) : f z = f 0 := by
  have hc := hf.continuousOn
  rw [closure_setOfPred_lt_im] at hc
  have him : ∀ w : ℂ, w.im ≤ 0 → 0 ≤ (starRingEnd ℂ w).im := fun w hw ↦ by simpa using hw
  have hd : Differentiable ℂ fun w ↦
      if 0 ≤ w.im then f w else (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) w := by
    rw [← differentiableOn_univ]
    refine differentiableOn_ite_im isOpen_univ (hc.mono inter_subset_right)
      (hf.differentiableOn.mono inter_subset_right) ?_ ?_ fun t _ ↦ ?_
    · exact continuous_conj.comp_continuousOn
        (hc.comp continuous_conj.continuousOn fun w hw ↦ him w hw.2)
    · intro w hw
      refine (differentiableAt_conj_conj_iff.2 (hf.differentiableAt
        (isOpen_lt continuous_const continuous_im) ?_)).differentiableWithinAt
      simpa using hw.2
    · simp [conj_eq_iff_im.2 (h t)]
  have hb : Bornology.IsBounded (range fun w ↦
      if 0 ≤ w.im then f w else (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) w) := by
    refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
    rintro _ ⟨w, rfl⟩
    dsimp only
    split_ifs with h0
    · exact hC w h0
    · simpa using hC _ (him w (not_le.1 h0).le)
  simpa [hz] using hd.apply_eq_apply_of_bounded hb z 0

end CftAnyons
