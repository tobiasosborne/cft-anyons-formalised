/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Uniqueness of bounded holomorphic functions on the upper half-plane

A function that is continuous and bounded on the closed upper half-plane, holomorphic inside, and
zero on a real interval around `0` is zero on the closed upper half-plane. The proof compares `g`
on a half disc of radius `ε` with `g z * exp (r * (ε + i z) ^ 2)`: the exponential has modulus at
most `1` on the half circle and is large on the imaginary axis when `r` is large.

## Main results

* `Complex.eq_zero_of_forall_abs_lt_of_nonneg_im`: the uniqueness.
-/

public section

open Set Filter Topology Metric

namespace Complex

variable {g : ℂ → ℂ} {C ε : ℝ}

/-- The bound from the maximum principle on the half disc of radius `ε`. -/
private theorem norm_mul_exp_le (hc : ContinuousOn g {z | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ g {z | 0 < z.im}) (hC : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ C)
    (h0 : ∀ x : ℝ, |x| < ε → g x = 0) {y : ℝ} (hy : 0 < y) (hyε : y < ε) {r : ℝ} (hr : 0 ≤ r) :
    ‖g (y * I)‖ * Real.exp (r * (ε - y) ^ 2) ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  let U : Set ℂ := ball 0 ε ∩ {z | 0 < z.im}
  let f : ℂ → ℂ := fun z ↦ g z * exp (r * (ε + z * I) ^ 2)
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hcl : closure U ⊆ closedBall 0 ε ∩ {z | 0 ≤ z.im} :=
    closure_minimal (inter_subset_inter ball_subset_closedBall fun z (hz : 0 < z.im) ↦ hz.le)
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_im))
  have hf : DiffContOnCl ℂ f U := by
    refine ⟨(hd.mono inter_subset_right).mul (by fun_prop), ?_⟩
    exact (hc.mono fun z hz ↦ (hcl hz).2).mul (by fun_prop)
  have hbd : ∀ z ∈ frontier U, ‖f z‖ ≤ C := by
    intro z hz
    rw [hUo.frontier_eq] at hz
    obtain ⟨hzn, hzi⟩ := hcl hz.1
    rw [mem_closedBall_zero_iff] at hzn
    have hzi' : 0 ≤ z.im := hzi
    rcases hzn.lt_or_eq with hlt | heq
    · have him : z.im = 0 := by
        by_contra hne
        exact hz.2 ⟨mem_ball_zero_iff.2 hlt, lt_of_le_of_ne hzi' (Ne.symm hne)⟩
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
      have hg : g z = 0 := by
        rw [hzr]
        exact h0 _ ((abs_re_le_norm z).trans_lt hlt)
      simpa [f, hg] using hC0
    · have hsq : z.re ^ 2 + z.im ^ 2 = ε ^ 2 := by
        rw [← heq, ← normSq_eq_norm_sq, normSq_apply]
        ring
      have him : z.im ≤ ε := heq ▸ (le_abs_self _).trans (abs_im_le_norm z)
      have hre : ((r : ℂ) * (ε + z * I) ^ 2).re = r * (-2 * z.im * (ε - z.im)) := by
        rw [re_ofReal_mul]
        congr 1
        simp [pow_two]
        linear_combination -hsq
      have hle : Real.exp ((r : ℂ) * (ε + z * I) ^ 2).re ≤ 1 := by
        rw [Real.exp_le_one_iff, hre]
        have := mul_nonneg hr (mul_nonneg hzi' (sub_nonneg.2 him))
        linarith
      calc ‖f z‖ = ‖g z‖ * Real.exp ((r : ℂ) * (ε + z * I) ^ 2).re := by
            rw [norm_mul, norm_exp]
        _ ≤ C * 1 := mul_le_mul (hC z hzi') hle (Real.exp_nonneg _) hC0
        _ = C := mul_one C
  have hmem : (y * I : ℂ) ∈ U := by
    refine ⟨?_, by simpa using hy⟩
    rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hy.le]
    exact hyε
  have h := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left) hf
    hbd (subset_closure hmem)
  have he : (r : ℂ) * (ε + y * I * I) ^ 2 = ((r * (ε - y) ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, I_mul_I]
    push_cast
    ring
  have hfy : ‖f (y * I)‖ = ‖g (y * I)‖ * Real.exp (r * (ε - y) ^ 2) := by
    change ‖g (y * I) * exp ((r : ℂ) * (ε + y * I * I) ^ 2)‖ = _
    rw [norm_mul, he, norm_exp, ofReal_re]
  exact hfy ▸ h

/-- The function vanishes on the imaginary axis near zero. -/
private theorem eq_zero_on_axis (hc : ContinuousOn g {z | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ g {z | 0 < z.im}) (hC : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ C)
    (h0 : ∀ x : ℝ, |x| < ε → g x = 0) {y : ℝ} (hy : 0 < y) (hyε : y < ε) : g (y * I) = 0 := by
  by_contra hne
  have hpos : 0 < ‖g (y * I)‖ * (ε - y) ^ 2 :=
    mul_pos (norm_pos_iff.2 hne) (pow_pos (sub_pos.2 hyε) 2)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (‖g (y * I)‖ * (ε - y) ^ 2))
  rw [div_lt_iff₀ hpos] at hn
  have h := norm_mul_exp_le hc hd hC h0 hy hyε n.cast_nonneg
  have hexp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((n : ℝ) * (ε - y) ^ 2))
    (norm_nonneg (g (y * I)))
  nlinarith [norm_nonneg (g (y * I))]

/-- A function that is continuous and bounded on the closed upper half-plane, holomorphic in the
open upper half-plane, and zero on a real interval around `0` is zero on the closed upper
half-plane. -/
theorem eq_zero_of_forall_abs_lt_of_nonneg_im (hc : ContinuousOn g {z | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ g {z | 0 < z.im}) (hC : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ C)
    (hε : 0 < ε) (h0 : ∀ x : ℝ, |x| < ε → g x = 0) {z : ℂ} (hz : 0 ≤ z.im) : g z = 0 := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hfreq : ∃ᶠ w in 𝓝[≠] (((ε / 2 : ℝ) : ℂ) * I), g w = 0 := by
    have ht : Tendsto (fun y : ℝ ↦ (y : ℂ) * I) (𝓝[≠] (ε / 2)) (𝓝[≠] (((ε / 2 : ℝ) : ℂ) * I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) * I).tendsto _).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy he
        exact hy (ofReal_injective (mul_right_cancel₀ I_ne_zero he))
    have hev : ∀ᶠ y : ℝ in 𝓝[≠] (ε / 2), g (y * I) = 0 := by
      filter_upwards [nhdsWithin_le_nhds
        (Ioo_mem_nhds (half_pos hε) (half_lt_self hε))] with y hy
      exact eq_zero_on_axis hc hd hC h0 hy.1 hy.2
    exact ht.frequently hev.frequently
  have hin : EqOn g 0 {z : ℂ | 0 < z.im} :=
    (hd.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected
      (by simpa using half_pos hε : ((ε / 2 : ℝ) : ℂ) * I ∈ {z : ℂ | 0 < z.im}) hfreq
  refine hin.of_subset_closure hc continuousOn_const (fun w (hw : 0 < w.im) ↦ hw.le) ?_ hz
  rw [closure_setOfPred_lt_im]

end Complex
