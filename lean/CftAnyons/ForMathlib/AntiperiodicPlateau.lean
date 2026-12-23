/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Smooth antiperiodic functions with a plateau -/

@[expose] public section

open Set
open scoped ContDiff

/-- For `p ≤ q < p + 1` there is a smooth function `α` with `α (t + 1) = -α t` that is `1` on
`[p, q]`. -/
theorem exists_contDiff_antiperiodic_plateau {p q : ℝ} (hpq : p ≤ q) (hq : q < p + 1) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ Function.Antiperiodic α 1 ∧ ∀ t ∈ Icc p q, α t = 1 := by
  -- The cosine `β` that is centred in `[p, q]`, normalised to be at least `1` on this interval.
  let r : ℝ := Real.cos (Real.pi * ((q - p) / 2))
  have hr : 0 < r := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let β (t : ℝ) : ℝ := Real.cos (Real.pi * (t - (p + q) / 2)) / r
  have hβ : ContDiff ℝ ∞ β := (Real.contDiff_cos.comp (by fun_prop)).div_const r
  have hper (t : ℝ) : β (t + 1) = -β t := by
    simp only [β]
    rw [← neg_div, ← Real.cos_add_pi]
    ring_nf
  refine ⟨fun t ↦ Real.smoothTransition (β t) - Real.smoothTransition (-β t),
    (Real.smoothTransition.contDiff.comp hβ).sub (Real.smoothTransition.contDiff.comp hβ.neg),
    fun t ↦ by simp only [hper, neg_neg, neg_sub], fun t ht ↦ ?_⟩
  have h₁ : 1 ≤ β t := by
    rw [one_le_div hr, ← Real.cos_abs (Real.pi * (t - (p + q) / 2)), abs_mul,
      abs_of_pos Real.pi_pos]
    have h₂ : |t - (p + q) / 2| ≤ (q - p) / 2 := abs_le.mpr
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by gcongr)
  change Real.smoothTransition (β t) - Real.smoothTransition (-β t) = 1
  rw [Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.zero_of_nonpos (by linarith),
    sub_zero]
