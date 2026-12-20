/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Topology.Algebra.Indicator

/-!
# Indicators of half-lines in the continuous functional calculus

The value of the real continuous functional calculus at the indicator of `[r, ∞)` is a star
projection for every element and every real `r`: if the indicator is not continuous on the spectrum,
the value is `0`. At thresholds outside the spectrum the indicator is continuous on it, and the
projections decrease in the threshold.
-/

@[expose] public section

open Set

/-- The indicator of `[r, ∞)` is continuous on every set that does not contain `r`. -/
theorem continuousOn_indicator_Ici_of_notMem {r : ℝ} {s : Set ℝ} (hr : r ∉ s) :
    ContinuousOn (indicator (Ici r) (1 : ℝ → ℝ)) s := by
  intro x hx
  refine (continuousOn_const.continuousAt_indicator ?_).continuousWithinAt
  rw [frontier_Ici, mem_singleton_iff]
  exact fun h ↦ hr (h ▸ hx)

variable {A : Type*} [TopologicalSpace A] [Ring A] [StarRing A] [Algebra ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- The functional calculus of the indicator of `[r, ∞)` is a star projection, for every `r`. If the
indicator is not continuous on the spectrum, or if `a` is not self-adjoint, it is `0`. -/
theorem isStarProjection_cfc_indicator_Ici (a : A) (r : ℝ) :
    IsStarProjection (cfc (indicator (Ici r) (1 : ℝ → ℝ)) a) := by
  refine ⟨?_, IsSelfAdjoint.cfc⟩
  by_cases h : ContinuousOn (indicator (Ici r) (1 : ℝ → ℝ)) (spectrum ℝ a)
  · rw [IsIdempotentElem, ← cfc_mul _ _ a h h]
    congr 1
    funext x
    by_cases hx : x ∈ Ici r <;> simp [hx]
  · rw [cfc_apply_of_not_continuousOn a h]
    exact IsIdempotentElem.zero

/-- For thresholds `q ≤ r` outside the spectrum, the projection at `q` fixes the one at `r`. -/
theorem cfc_indicator_Ici_mul_cfc_indicator_Ici {a : A} {q r : ℝ} (hqr : q ≤ r)
    (hq : q ∉ spectrum ℝ a) (hr : r ∉ spectrum ℝ a) :
    cfc (indicator (Ici q) (1 : ℝ → ℝ)) a * cfc (indicator (Ici r) (1 : ℝ → ℝ)) a =
      cfc (indicator (Ici r) (1 : ℝ → ℝ)) a := by
  rw [← cfc_mul _ _ a (continuousOn_indicator_Ici_of_notMem hq)
    (continuousOn_indicator_Ici_of_notMem hr)]
  congr 1
  funext x
  by_cases hx : x ∈ Ici r
  · simp [hx, show x ∈ Ici q from hqr.trans hx]
  · simp [hx]
