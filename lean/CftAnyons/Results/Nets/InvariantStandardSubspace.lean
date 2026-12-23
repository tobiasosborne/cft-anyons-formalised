/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ModularUnitary

/-! # A standard subspace that the modular unitaries preserve -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **An invariant standard subspace is everything.** A standard subspace of `K` that the modular
unitaries of `K` preserve is `K`. `module: invariant-standard-subspace.main` -/
theorem eq_of_modularUnitary_invariant {K L : StandardSubspace H}
    (hLK : L.toClosedSubmodule ≤ K.toClosedSubmodule)
    (hL : ∀ t : ℝ, ∀ x ∈ L.toClosedSubmodule, modularUnitary K t x ∈ L.toClosedSubmodule) :
    L = K := by
  sorry

end CftAnyons
