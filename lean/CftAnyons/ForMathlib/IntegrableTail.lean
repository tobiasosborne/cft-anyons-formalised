/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The tail of an integrable function on the real line
-/

@[expose] public section

open Filter MeasureTheory Topology

/-- The integral of the norm of an integrable function outside `[-T, T]` is small for some `T`. -/
theorem MeasureTheory.Integrable.exists_integral_indicator_compl_lt
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∫ t, (Set.Icc (-T) T)ᶜ.indicator (fun t ↦ ‖f t‖) t < ε := by
  have h : Tendsto (fun n : ℕ ↦ ∫ t, (Set.Icc (-(n : ℝ)) n)ᶜ.indicator (fun t ↦ ‖f t‖) t) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
      (fun n ↦ (hf.norm.indicator measurableSet_Icc.compl).aestronglyMeasurable) hf.norm
      (fun n ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)]
      exact Set.indicator_le_self' (fun _ _ ↦ norm_nonneg _) _
    · obtain ⟨n, hn⟩ := exists_nat_ge |t|
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun k hk ↦ ?_)
      have : |t| ≤ k := hn.trans (by exact_mod_cast hk)
      exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (abs_le.mp this)) _).symm
  rw [integral_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually_lt_const hε).exists
  exact ⟨n, hn⟩
