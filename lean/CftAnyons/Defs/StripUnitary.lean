/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The unitary group of a strip generator -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
/-- The bounded solution of `U ∘L X = gₜ(X)` chosen by classical choice, where `gₜ` is the
continuous function `z ↦ z * exp (-t * log ‖z‖ * I)`. For an injective positive contraction it
is the unitary at time `t`. If no solution exists, the junk value is `0`. If `X` is nonnormal,
the complex calculus returns the junk value `0` on the right, and the definition chooses a
solution of `U ∘L X = 0`. In any nonunique case the choice is unspecified. `db: strip-unitary` -/
noncomputable def stripUnitary (X : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  if h : ∃ U : H →L[ℂ] H, U ∘L X =
      cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X then
    h.choose
  else 0

/-- When a solution exists, the chosen operator solves the defining equation.
`db: strip-unitary` -/
theorem stripUnitary_comp (X : H →L[ℂ] H) (t : ℝ)
    (h : ∃ U : H →L[ℂ] H, U ∘L X =
      cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X) :
    stripUnitary X t ∘L X =
      cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X := by
  rw [stripUnitary, dite_eq_left h]
  exact h.choose_spec

/-- The chosen operator is zero when the defining equation has no bounded solution.
`db: strip-unitary` -/
theorem stripUnitary_eq_zero_of_not_exists (X : H →L[ℂ] H) (t : ℝ)
    (h : ¬ ∃ U : H →L[ℂ] H, U ∘L X =
      cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X) :
    stripUnitary X t = 0 := by
  rw [stripUnitary, dite_eq_right h]

end CftAnyons
