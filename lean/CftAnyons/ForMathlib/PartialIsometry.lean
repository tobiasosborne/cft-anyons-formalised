/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Partial isometries with a given initial projection

An operator `T` between Hilbert spaces with `T† T = P` for an orthogonal projection `P` is a
contraction, does not see the complement of `P`, and `T T†` is an orthogonal projection.
-/

@[expose] public section

open scoped InnerProduct

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {T : E →L[ℂ] F} {P : E →L[ℂ] E}

/-- An operator with an initial projection has norm at most one. -/
theorem norm_le_one_of_adjoint_comp_self_eq (hP : IsStarProjection P) (hT : T† ∘L T = P) :
    ‖T‖ ≤ 1 := by
  have h : ‖T‖ * ‖T‖ ≤ 1 := by
    rw [← norm_adjoint_comp_self, hT]
    exact hP.norm_le
  nlinarith [norm_nonneg T]

/-- An operator with initial projection `P` does not see the complement of `P`. -/
theorem comp_eq_self_of_adjoint_comp_self_eq (hP : IsStarProjection P) (hT : T† ∘L T = P) :
    T ∘L P = T := by
  ext x
  change T (P x) = T x
  rw [← sub_eq_zero, ← map_sub]
  have hx : P x - x ∈ T.ker := by
    rw [← T.ker_adjoint_comp_self, hT]
    change P (P x - x) = 0
    rw [map_sub, ← comp_apply]
    change (P * P) x - P x = 0
    rw [hP.isIdempotentElem.eq, sub_self]
  exact hx

/-- The final projection of an operator with an initial projection. -/
theorem isStarProjection_comp_adjoint (hP : IsStarProjection P) (hT : T† ∘L T = P) :
    IsStarProjection (T ∘L T†) := by
  constructor
  · change (T ∘L T†) ∘L T ∘L T† = T ∘L T†
    rw [comp_assoc, ← comp_assoc (T†), hT, ← comp_assoc,
      comp_eq_self_of_adjoint_comp_self_eq hP hT]
  · change (T ∘L T†)† = T ∘L T†
    rw [adjoint_comp, adjoint_adjoint]

end ContinuousLinearMap
