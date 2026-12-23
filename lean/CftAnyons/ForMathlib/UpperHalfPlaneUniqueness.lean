/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Uniqueness of holomorphic functions on the upper half-plane and on a half disc

A function that is continuous on the closed upper half disc of radius `ε`, holomorphic inside, and
zero on the real interval `(-ε, ε)` is zero on the imaginary axis. The proof compares `g` with
`exp (r * (ε + i z) ^ 2) • g z`: the exponential has modulus at most `1` on the half circle and is
large on the imaginary axis when `r` is large. A bounded function on the closed upper half-plane
that is zero on a real interval around `0` is then zero.

## Main results

* `Complex.eq_zero_mul_I_of_forall_abs_lt`: the uniqueness on the half disc.
* `Complex.eq_mul_I_of_forall_ofReal_eq`: two functions on the upper half-plane with the same
  boundary values agree on the imaginary axis.
* `Complex.eq_zero_of_forall_abs_lt_of_nonneg_im`: the uniqueness on the half-plane.
-/

public section

open Set Filter Topology Metric

namespace Complex

variable {C ε : ℝ}

section HalfDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℂ → E}

private theorem closure_halfDisc_subset :
    closure (ball (0 : ℂ) ε ∩ {z | 0 < z.im}) ⊆ closedBall 0 ε ∩ {z | 0 ≤ z.im} :=
  closure_minimal (inter_subset_inter ball_subset_closedBall fun z (hz : 0 < z.im) ↦ hz.le)
    (isClosed_closedBall.inter (isClosed_le continuous_const continuous_im))

private theorem mul_I_mem_halfDisc {y : ℝ} (hy : 0 < y) (hyε : y < ε) :
    (y * I : ℂ) ∈ ball (0 : ℂ) ε ∩ {z | 0 < z.im} := by
  refine ⟨?_, by simpa using hy⟩
  rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hy.le]
  exact hyε

/-- The bound from the maximum principle on the half disc of radius `ε`. -/
private theorem exp_mul_norm_le (hg : DiffContOnCl ℂ g (ball 0 ε ∩ {z | 0 < z.im}))
    (hC : ∀ z ∈ closure (ball (0 : ℂ) ε ∩ {z | 0 < z.im}), ‖g z‖ ≤ C)
    (h0 : ∀ x : ℝ, |x| < ε → g x = 0) {y : ℝ} (hy : 0 < y) (hyε : y < ε) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (r * (ε - y) ^ 2) * ‖g (y * I)‖ ≤ C := by
  have hmem := subset_closure (mul_I_mem_halfDisc hy hyε)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ hmem)
  have hUo : IsOpen (ball (0 : ℂ) ε ∩ {z | 0 < z.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  let f : ℂ → E := fun z ↦ exp (r * (ε + z * I) ^ 2) • g z
  have hf : DiffContOnCl ℂ f (ball 0 ε ∩ {z | 0 < z.im}) :=
    DiffContOnCl.smul (Differentiable.diffContOnCl (by fun_prop)) hg
  have hbd : ∀ z ∈ frontier (ball (0 : ℂ) ε ∩ {z | 0 < z.im}), ‖f z‖ ≤ C := by
    intro z hz
    rw [hUo.frontier_eq] at hz
    obtain ⟨hzn, hzi⟩ := closure_halfDisc_subset hz.1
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
      calc ‖f z‖ = Real.exp ((r : ℂ) * (ε + z * I) ^ 2).re * ‖g z‖ := by
            rw [norm_smul, norm_exp]
        _ ≤ 1 * C := mul_le_mul hle (hC z hz.1) (norm_nonneg _) zero_le_one
        _ = C := one_mul C
  have h := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left) hf
    hbd hmem
  have he : (r : ℂ) * (ε + y * I * I) ^ 2 = ((r * (ε - y) ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, I_mul_I]
    push_cast
    ring
  have hfy : ‖f (y * I)‖ = Real.exp (r * (ε - y) ^ 2) * ‖g (y * I)‖ := by
    change ‖exp ((r : ℂ) * (ε + y * I * I) ^ 2) • g (y * I)‖ = _
    rw [norm_smul, he, norm_exp, ofReal_re]
  exact hfy ▸ h

/-- A function that is continuous on the closed upper half disc of radius `ε`, holomorphic inside,
and zero on the real interval `(-ε, ε)` is zero on the imaginary axis. -/
theorem eq_zero_mul_I_of_forall_abs_lt (hg : DiffContOnCl ℂ g (ball 0 ε ∩ {z | 0 < z.im}))
    (h0 : ∀ x : ℝ, |x| < ε → g x = 0) {y : ℝ} (hy : 0 ≤ y) (hyε : y < ε) : g (y * I) = 0 := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa using h0 0 (by simpa using hyε)
  obtain ⟨C, hC⟩ := ((isBounded_ball.subset inter_subset_left).isCompact_closure
    (s := ball (0 : ℂ) ε ∩ {z | 0 < z.im})).exists_bound_of_continuousOn hg.continuousOn
  by_contra hne
  have hpos : 0 < ‖g (y * I)‖ * (ε - y) ^ 2 :=
    mul_pos (norm_pos_iff.2 hne) (pow_pos (sub_pos.2 hyε) 2)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (‖g (y * I)‖ * (ε - y) ^ 2))
  rw [div_lt_iff₀ hpos] at hn
  have h := exp_mul_norm_le hg hC h0 hy hyε n.cast_nonneg
  have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((n : ℝ) * (ε - y) ^ 2))
    (norm_nonneg (g (y * I)))
  nlinarith [norm_nonneg (g (y * I))]

/-- Two functions that are continuous on the closed upper half-plane, holomorphic inside, and equal
on the real line are equal on the imaginary axis. They need not be bounded. -/
theorem eq_mul_I_of_forall_ofReal_eq {f : ℂ → E} (hf : DiffContOnCl ℂ f {z | 0 < z.im})
    (hg : DiffContOnCl ℂ g {z | 0 < z.im}) (h : ∀ x : ℝ, f x = g x) {y : ℝ} (hy : 0 ≤ y) :
    f (y * I) = g (y * I) :=
  sub_eq_zero.1 <| eq_zero_mul_I_of_forall_abs_lt (g := f - g)
    ((hf.sub hg).mono inter_subset_right) (fun x _ ↦ sub_eq_zero.2 (h x)) hy (lt_add_one y)

end HalfDisc

variable {g : ℂ → ℂ}

/-- A function that is continuous and bounded on the closed upper half-plane, holomorphic in the
open upper half-plane, and zero on a real interval around `0` is zero on the closed upper
half-plane. The proof does not use the bound. -/
theorem eq_zero_of_forall_abs_lt_of_nonneg_im (hc : ContinuousOn g {z | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ g {z | 0 < z.im}) (_hC : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ C)
    (hε : 0 < ε) (h0 : ∀ x : ℝ, |x| < ε → g x = 0) {z : ℂ} (hz : 0 ≤ z.im) : g z = 0 := by
  have hg : DiffContOnCl ℂ g {z | 0 < z.im} := ⟨hd, by rwa [closure_setOfPred_lt_im]⟩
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
      exact eq_zero_mul_I_of_forall_abs_lt (hg.mono inter_subset_right) h0 hy.1.le hy.2
    exact ht.frequently hev.frequently
  have hin : EqOn g 0 {z : ℂ | 0 < z.im} :=
    (hd.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected
      (by simpa using half_pos hε : ((ε / 2 : ℝ) : ℂ) * I ∈ {z : ℂ | 0 < z.im}) hfreq
  refine hin.of_subset_closure hc continuousOn_const (fun w (hw : 0 < w.im) ↦ hw.le) ?_ hz
  rw [closure_setOfPred_lt_im]

end Complex
