/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Minimal projections in operator algebras -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nonzero projection whose corner in the algebra is scalar. `db: minimal-projection` -/
def IsMinimalProjection (B : StarSubalgebra ℂ (H →L[ℂ] H)) (e : H →L[ℂ] H) : Prop :=
  e ∈ B ∧ IsStarProjection e ∧ e ≠ 0 ∧ ∀ b ∈ B, ∃ c : ℂ, e * b * e = c • e

end CftAnyons
