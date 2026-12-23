/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ModularUnitary
public import Mathlib.Analysis.Calculus.DiffContOnCl

/-! # The modular unitaries of a standard subspace -/

@[expose] public section

open Complex

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (K : StandardSubspace H)

/-- The modular unitaries are unitary. `module: standard-subspace-modular.unitary` -/
theorem modularUnitary_mem_unitary (t : ℝ) : modularUnitary K t ∈ unitary (H →L[ℂ] H) := by
  sorry

/-- The modular unitaries form a group. `module: standard-subspace-modular.add` -/
theorem modularUnitary_add (s t : ℝ) :
    modularUnitary K (s + t) = modularUnitary K s * modularUnitary K t := by
  sorry

/-- A unitary carries modular unitaries to modular unitaries.
`module: standard-subspace-modular.conj` -/
theorem modularUnitary_conj {K L : StandardSubspace H} {W : H →L[ℂ] H}
    (hW : W ∈ unitary (H →L[ℂ] H))
    (hKL : ∀ x, W x ∈ L.toClosedSubmodule ↔ x ∈ K.toClosedSubmodule) (t : ℝ) :
    modularUnitary L t = W * modularUnitary K t * star W := by
  sorry

/-- **The modular unitaries preserve the standard subspace.**
`module: standard-subspace-modular.invariant` -/
theorem modularUnitary_apply_mem (t : ℝ) {x : H} (hx : x ∈ K.toClosedSubmodule) :
    modularUnitary K t x ∈ K.toClosedSubmodule := by
  sorry

/-- The symplectic complement has the inverse modular unitaries.
`module: standard-subspace-modular.complement` -/
theorem modularUnitary_symplComp (t : ℝ) :
    modularUnitary K.symplComp t = modularUnitary K (-t) := by
  sorry

/-- The vectors of `K` whose modular orbit continues to the strip `0 ≤ Im z ≤ 1 / 2`, with values
in the symplectic complement on the upper line, are dense in `K`.
`module: standard-subspace-modular.strip` -/
theorem mem_closure_modular_strip {x : H} (hx : x ∈ K.toClosedSubmodule) :
    x ∈ closure {y | y ∈ K.toClosedSubmodule ∧ ∃ g : ℂ → H,
      DiffContOnCl ℂ g (im ⁻¹' Set.Ioo 0 (1 / 2)) ∧
      (∃ C, ∀ z ∈ im ⁻¹' Set.Icc 0 (1 / 2), ‖g z‖ ≤ C) ∧
      (∀ t : ℝ, g t = modularUnitary K (-t) y) ∧
      ∀ t : ℝ, g (t + I / 2) ∈ K.symplComp.toClosedSubmodule} := by
  sorry

/-- **An invariant standard subspace is everything.** A standard subspace of `K` that the modular
unitaries of `K` preserve is `K`. `module: standard-subspace-modular.eq` -/
theorem eq_of_modularUnitary_invariant {K L : StandardSubspace H}
    (hLK : L.toClosedSubmodule ≤ K.toClosedSubmodule)
    (hL : ∀ t : ℝ, ∀ x ∈ L.toClosedSubmodule, modularUnitary K t x ∈ L.toClosedSubmodule) :
    L = K := by
  sorry

end CftAnyons
