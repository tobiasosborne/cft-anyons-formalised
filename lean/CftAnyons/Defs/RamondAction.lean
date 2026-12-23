/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusCover
public import CftAnyons.Defs.RamondVector
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The Möbius maps on the one-particle vectors of real periodic functions

A lifted Möbius map `f` acts on the real periodic functions as densities of weight one half:
`k` goes to the function `k'` with `k t = √(f' t) * k' (f t)`. The vector `i δ₀`, which belongs to no
function, is fixed.
-/

@[expose] public section

open MeasureTheory

namespace CftAnyons

/-- `r` is the action of the element `g` of the covering group on the vectors of real periodic
functions, with weight one half, and the identity on the vector `i δ₀`. `db: ramond-action` -/
def IsRamondAction (g : mobiusCover)
    (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  r (Complex.I • lp.single 2 0 1) = Complex.I • lp.single 2 0 1 ∧
    ∀ (k k' : TurnL2) (y y' : lp (fun _ : ℕ ↦ ℂ) 2), IsRamondVector k y → IsRamondVector k' y' →
      (∀ᵐ t : ℝ, k t = Real.sqrt (deriv (fun s ↦ g.1.2 s) t) * k' (g.1.2 t : ℝ)) → r y = y'

end CftAnyons
