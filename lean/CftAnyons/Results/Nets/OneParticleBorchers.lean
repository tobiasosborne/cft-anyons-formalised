/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ModularUnitary
public import CftAnyons.Defs.UpperExtension

/-! # The one-particle theorem of Borchers -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The one-particle theorem of Borchers.** Let a family of operators with a contractive extension
to the upper half-plane and `T (-a) = (T a)†` map a standard subspace into itself for `a ≥ 0`. Then
the modular unitaries scale the parameter by `exp (-2 π t)`. `module: one-particle-borchers.main` -/
theorem HasUpperExtension.modularUnitary_mul_mul {T : ℝ → H →L[ℂ] H} (hT : HasUpperExtension T)
    (hstar : ∀ a, T (-a) = star (T a)) {K : StandardSubspace H}
    (hK : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K.toClosedSubmodule, T a x ∈ K.toClosedSubmodule) (t a : ℝ) :
    modularUnitary K t * T a * modularUnitary K (-t) = T (Real.exp (-(2 * Real.pi * t)) * a) := by
  sorry

end CftAnyons
