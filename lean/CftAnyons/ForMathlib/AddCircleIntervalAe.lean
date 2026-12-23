/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Properties that hold almost everywhere on the circle and on an interval

A property of points of `ℝ / ℤ T` holds almost everywhere if and only if it holds for almost every
real number in an open interval of length `T`. The property need not be measurable.
-/

@[expose] public section

open MeasureTheory Set

namespace AddCircle

variable {T : ℝ} [Fact (0 < T)]

/-- A property holds almost everywhere on the circle of length `T` if and only if it holds for the
classes of almost all real numbers in `(a, a + T)`. -/
theorem ae_iff_ae_mem_Ioo (a : ℝ) {p : AddCircle T → Prop} :
    (∀ᵐ t, p t) ↔ ∀ᵐ t : ℝ, t ∈ Ioo a (a + T) → p t := by
  rw [← ae_restrict_iff' measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine ⟨(AddCircle.measurePreserving_mk T a).quasiMeasurePreserving.ae, fun h ↦ ?_⟩
  filter_upwards [(measurePreserving_equivIoc T).quasiMeasurePreserving.ae
    ((ae_restrict_iff_subtype measurableSet_Ioc).mp h)] with t ht
  rwa [coe_equivIoc] at ht

end AddCircle
