/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import CftAnyons.ForMathlib.PeriodicDilation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth periodic plateau functions -/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

/-- For `a < a' ≤ b' < b < a + 1` there is a smooth function of period one that is `1` on `[a', b']`
and `0` on `[b, a + 1]`. -/
theorem exists_contDiff_periodic_plateau {a a' b' b : ℝ} (ha : a < a') (hab : a' ≤ b')
    (hb : b' < b) (hba : b < a + 1) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ Function.Periodic α 1 ∧ (∀ t ∈ Icc a' b', α t = 1) ∧
      ∀ t ∈ Icc b (a + 1), α t = 0 := by
  have ha₀ : 0 < a' - a := sub_pos.mpr ha
  have hb₀ : 0 < b - b' := sub_pos.mpr hb
  let β (t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (a' - a)) *
    Real.smoothTransition ((b - t) / (b - b'))
  have hβ : ContDiff ℝ ∞ β := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hβl (t : ℝ) (ht : t ≤ a) : β t = 0 := mul_eq_zero_of_left
    (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) ha₀.le)) _
  have hβr (t : ℝ) (ht : b ≤ t) : β t = 0 := mul_eq_zero_of_right _
    (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hb₀.le))
  -- The fundamental interval starts at the middle `c` of the gap.
  obtain ⟨c, hc⟩ : ∃ c, c = (a + b - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨α, hα, hαβ, hloc⟩ := exists_periodic_extension (β := β) (a := c) (a' := a) (b' := b)
    (by linarith) (by linarith) fun t ht ↦ by
      rcases le_total t a with h | h
      · exact hβl t h
      · exact hβr t (not_le.mp fun h' ↦ ht ⟨h, h'⟩).le
  refine ⟨α, contDiff_iff_contDiffAt.mpr fun t ↦ ?_, hα, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hloc t
    exact (hβ.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hn
  · rw [hαβ t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    change _ * _ = _
    rw [Real.smoothTransition.one_of_one_le ((one_le_div ha₀).mpr (by linarith [ht.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div hb₀).mpr (by linarith [ht.2])), one_mul]
  · rcases le_total t (c + 1) with h | h
    · rw [hαβ t ⟨by linarith [ht.1], h⟩, hβr t ht.1]
    · rw [← hα.sub_eq t, hαβ (t - 1) ⟨by linarith, by linarith [ht.2]⟩,
        hβl _ (by linarith [ht.2])]
