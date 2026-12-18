/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The principal root of a unitary

## Main definitions

* `CftAnyons.principalRoot`: the value at a unitary `S` of `e^{iφ} ↦ e^{iφ/R}`, `φ ∈ (-π, π]`.
-/

@[expose] public section

namespace CftAnyons

/-- The principal `R`-th root of an operator `S`: the continuous functional calculus applied to
`z ↦ exp (i arg z / R)`, whose argument lies in `(-π, π]`. It has the intended meaning for a unitary
`S` on a finite-dimensional space, where the spectrum is finite and the function is continuous on
it. Otherwise it may be the junk value of the calculus. `db: principal-root` -/
noncomputable def principalRoot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : ℕ) (S : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (fun z : ℂ ↦ Complex.exp ((z.arg / R : ℝ) * Complex.I)) S

end CftAnyons
