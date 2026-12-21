/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # The norm bound for operators that agree off a projection -/

@[expose] public section

namespace CftAnyons

/-- Agreement after applying `1 - E` bounds the difference by the sum of the two norms
after applying `E`.

`module: bad-event-bound.bound` -/
theorem norm_sub_le_two_mul_of_projection {H 𝒟 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
    (A B : H →L[ℂ] 𝒟) (E : 𝒟 →L[ℂ] 𝒟)
    (hAB : (1 - E) ∘L A = (1 - E) ∘L B)
    (c : ℝ) (hA : ‖E ∘L A‖ ≤ c) (hB : ‖E ∘L B‖ ≤ c) : ‖A - B‖ ≤ 2 * c := by
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp] at hAB
  have hdiff : A - B = E ∘L A - E ∘L B := sub_eq_sub_iff_sub_eq_sub.mp hAB
  rw [hdiff]
  calc
    ‖E ∘L A - E ∘L B‖ ≤ ‖E ∘L A‖ + ‖E ∘L B‖ := norm_sub_le _ _
    _ ≤ 2 * c := by rw [two_mul]; exact add_le_add hA hB

end CftAnyons
