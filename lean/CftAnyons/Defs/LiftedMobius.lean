/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusAction

/-! # Lifts of the real Möbius action to the angle line -/

@[expose] public section

namespace CftAnyons

/-- `φ : ℝ → ℝ` is a lift of a Möbius transformation of the circle `ℝ / 2πℤ`, in the angle
`θ ↦ netCayley⁻¹ (exp iθ)`. `db: lifted-mobius-map` -/
def IsLiftedMobius (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ,
    ∀ θ, Circle.exp (φ θ) = netCayley (g • netCayley.symm (Circle.exp θ))

end CftAnyons
