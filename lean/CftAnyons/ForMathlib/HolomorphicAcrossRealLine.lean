/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Holomorphic functions across the real line

A continuous function on an open set of the complex plane that is holomorphic off the real line is
holomorphic. So two holomorphic functions, one above and one below the real line, that have the same
continuous boundary values there are together one holomorphic function.

## Main results

* `Complex.differentiableOn_of_im_ne_zero`: the real line is removable for continuous functions.
* `Complex.differentiableOn_ite_im`: the gluing of two functions along the real line.
-/

public section

open Set MeasureTheory
open scoped Interval

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Cauchy's theorem for a rectangle whose interior does not meet the real line. -/
private theorem wedgeIntegral_add_eq_zero_of_notMem {f : ℂ → E} {z w : ℂ}
    (hc : ContinuousOn f (Rectangle z w))
    (hd : ∀ x ∈ Rectangle z w, x.im ≠ 0 → DifferentiableAt ℂ f x)
    (h0 : (0 : ℝ) ∉ Ioo (min z.im w.im) (max z.im w.im)) :
    wedgeIntegral z w f + wedgeIntegral w z f = 0 := by
  rw [wedgeIntegral_add_wedgeIntegral_eq]
  refine integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f z w ∅ countable_empty
    hc fun x hx ↦ ?_
  obtain ⟨⟨hxr, hxi⟩, -⟩ := hx
  exact hd x ⟨Ioo_subset_Icc_self hxr, Ioo_subset_Icc_self hxi⟩ fun h ↦ h0 (h ▸ hxi)

/-- The integral over the boundary of a rectangle is the sum of those over its two parts above and
below the real line. -/
private theorem wedgeIntegral_split {f : ℂ → E} {z w : ℂ} (hc : ContinuousOn f (Rectangle z w))
    (h0 : (0 : ℝ) ∈ [[z.im, w.im]]) :
    wedgeIntegral z w f + wedgeIntegral w z f =
      (wedgeIntegral z w.re f + wedgeIntegral w.re z f) +
        (wedgeIntegral z.re w f + wedgeIntegral w z.re f) := by
  have hv : ∀ a ∈ [[z.re, w.re]], (∫ y in z.im..w.im, f (a + y * I)) =
      (∫ y in z.im..0, f (a + y * I)) + ∫ y in (0 : ℝ)..w.im, f (a + y * I) := by
    intro a ha
    have hco : ContinuousOn (fun y : ℝ ↦ f (a + y * I)) [[z.im, w.im]] :=
      hc.comp (by fun_prop) fun y hy ↦ by simpa [Rectangle, mem_reProdIm] using ⟨ha, hy⟩
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact (hco.mono (uIcc_subset_uIcc_left h0)).intervalIntegrable
    · exact (hco.mono (uIcc_subset_uIcc_right h0)).intervalIntegrable
  simp only [wedgeIntegral_add_wedgeIntegral_eq, ofReal_re, ofReal_im,
    hv _ left_mem_uIcc, hv _ right_mem_uIcc, smul_add]
  abel

/-- Two functions that are continuous above and below the real line in a set, up to the real line,
and equal there are together one continuous function. -/
theorem continuousOn_ite_im {X : Type*} [TopologicalSpace X] {F G : ℂ → X} {s : Set ℂ}
    (hF : ContinuousOn F (s ∩ {z | 0 ≤ z.im})) (hG : ContinuousOn G (s ∩ {z | z.im ≤ 0}))
    (h : ∀ t : ℝ, (t : ℂ) ∈ s → F t = G t) :
    ContinuousOn (fun z ↦ if 0 ≤ z.im then F z else G z) s := by
  refine ContinuousOn.if (fun z hz ↦ ?_) ?_ ?_
  · have him : z.im = 0 := by simpa using hz.2
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hzr]
    exact h _ (hzr ▸ hz.1)
  · rwa [(isClosed_le continuous_const continuous_im).closure_eq]
  · simpa only [not_le, closure_setOfPred_im_lt] using hG

variable [CompleteSpace E]

/-- A continuous function on an open set that is holomorphic off the real line is holomorphic. -/
theorem differentiableOn_of_im_ne_zero {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨fun z w hzw ↦ ?_, hc⟩
  rw [← add_eq_zero_iff_eq_neg]
  by_cases h0 : (0 : ℝ) ∈ [[z.im, w.im]]
  · have h1 : Rectangle z w.re ⊆ Rectangle z w := fun x hx ↦
      ⟨by simpa using hx.1, uIcc_subset_uIcc_left h0 (by simpa using hx.2)⟩
    have h2 : Rectangle z.re w ⊆ Rectangle z w := fun x hx ↦
      ⟨by simpa using hx.1, uIcc_subset_uIcc_right h0 (by simpa using hx.2)⟩
    rw [wedgeIntegral_split (hc.mono hzw) h0,
      wedgeIntegral_add_eq_zero_of_notMem (hc.mono (h1.trans hzw)) (fun x hx ↦ hd x (hzw (h1 hx))),
      wedgeIntegral_add_eq_zero_of_notMem (hc.mono (h2.trans hzw)) (fun x hx ↦ hd x (hzw (h2 hx))),
      add_zero]
    · simp only [ofReal_im, mem_Ioo, min_lt_iff, lt_max_iff, lt_irrefl]
      grind
    · simp only [ofReal_im, mem_Ioo, min_lt_iff, lt_max_iff, lt_irrefl]
      grind
  · exact wedgeIntegral_add_eq_zero_of_notMem (hc.mono hzw) (fun x hx ↦ hd x (hzw hx))
      fun h ↦ h0 (Ioo_subset_Icc_self h)

/-- Two functions that are holomorphic above and below the real line in an open set, continuous up
to the real line, and equal there are together one holomorphic function. -/
theorem differentiableOn_ite_im {F G : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hFc : ContinuousOn F (U ∩ {z | 0 ≤ z.im})) (hFd : DifferentiableOn ℂ F (U ∩ {z | 0 < z.im}))
    (hGc : ContinuousOn G (U ∩ {z | z.im ≤ 0})) (hGd : DifferentiableOn ℂ G (U ∩ {z | z.im < 0}))
    (h : ∀ t : ℝ, (t : ℂ) ∈ U → F t = G t) :
    DifferentiableOn ℂ (fun z ↦ if 0 ≤ z.im then F z else G z) U := by
  refine differentiableOn_of_im_ne_zero hU (continuousOn_ite_im hFc hGc h) fun z hz hz0 ↦ ?_
  rcases hz0.lt_or_gt with hlt | hgt
  · have ho : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
    refine (hGd.differentiableAt ((hU.inter ho).mem_nhds ⟨hz, hlt⟩)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hlt] with x hx
    exact ite_eq_right (not_le.2 hx)
  · have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
    refine (hFd.differentiableAt ((hU.inter ho).mem_nhds ⟨hz, hgt⟩)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hgt] with x hx
    exact ite_eq_left (le_of_lt hx)

end Complex
