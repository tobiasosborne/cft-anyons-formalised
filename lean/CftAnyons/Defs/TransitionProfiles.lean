/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Profiles of a transition -/

@[expose] public section

open scoped Real

namespace CftAnyons

/-- The four profile derivatives of a transition `G` at sign `σ`: the derivatives
of `sin (π / 2 * G)`, `cos (π / 2 * G)`, `exp (π * σ * G * I) * cos (π / 2 * G)` and
`-exp (π * σ * G * I) * sin (π / 2 * G)`, as complex-valued functions. With
`σ = (-1) ^ (D + 1)` these are the derivatives of the factors of the bank windows.
`db: transition-profiles` -/
noncomputable def transitionProfiles (G : ℝ → ℝ) (σ : ℝ) : Set (ℝ → ℂ) :=
  {deriv (fun x ↦ (Real.sin (π / 2 * G x) : ℂ)),
    deriv (fun x ↦ (Real.cos (π / 2 * G x) : ℂ)),
    deriv (fun x ↦ Complex.exp (π * σ * G x * Complex.I) * Real.cos (π / 2 * G x)),
    deriv (fun x ↦ -Complex.exp (π * σ * G x * Complex.I) * Real.sin (π / 2 * G x))}

end CftAnyons
