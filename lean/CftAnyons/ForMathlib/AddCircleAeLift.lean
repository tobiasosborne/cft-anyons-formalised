/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Null sets of the additive circle on the line

The projection from the line to the additive circle pulls null sets back to null sets. So a property
that holds almost everywhere on the circle holds at the class of almost every real number.
-/

public section

open MeasureTheory Set

namespace AddCircle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The projection from the line to the additive circle pulls null sets back to null sets. -/
theorem quasiMeasurePreserving_mk :
    QuasiMeasurePreserving (fun t : ℝ ↦ (t : AddCircle T)) := by
  refine ⟨AddCircle.measurable_mk'.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h₀ ↦ ?_⟩
  rw [Measure.map_apply AddCircle.measurable_mk' hs]
  have h (n : ℤ) : volume ((fun t : ℝ ↦ (t : AddCircle T)) ⁻¹' s ∩
      Ioc (n • T) ((n + 1) • T)) = 0 := by
    have h₁ := (AddCircle.measurePreserving_mk T (n • T)).measure_preimage hs.nullMeasurableSet
    rw [h₀, Measure.restrict_apply (AddCircle.measurable_mk' hs)] at h₁
    rwa [add_smul, one_smul]
  refine measure_mono_null (fun t ht ↦ ?_) (measure_iUnion_null h)
  obtain ⟨n, hn⟩ := mem_iUnion.mp ((iUnion_Ioc_zsmul hT.out).symm ▸ mem_univ t)
  exact mem_iUnion.mpr ⟨n, ht, hn⟩

end AddCircle
