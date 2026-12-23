/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ModularUnitary
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Calculus.DiffContOnCl

/-! # The modular unitaries of a standard subspace -/

@[expose] public section

open Complex
open scoped ClosedSubmodule

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (K : StandardSubspace H)

/-- **The algebra of the real projection onto a standard subspace.** The linear part `X` of the real
projection `P` lies between `0` and `1`, both `X` and `1 - X` are injective, and the symplectic
complement has the linear part `1 - X`. The antilinear part `B = P - X` satisfies
`B X = (1 - X) B` and `B² = X (1 - X)`. `module: standard-subspace-modular.linear_part` -/
theorem realProjLinearPart_properties :
    0 ≤ realProjLinearPart K.toClosedSubmodule ∧ realProjLinearPart K.toClosedSubmodule ≤ 1 ∧
      Function.Injective (realProjLinearPart K.toClosedSubmodule) ∧
      Function.Injective (1 - realProjLinearPart K.toClosedSubmodule : H →L[ℂ] H) ∧
      realProjLinearPart K.symplComp.toClosedSubmodule =
        1 - realProjLinearPart K.toClosedSubmodule ∧
      ∃ B : H →SL[starRingEnd ℂ] H,
        (∀ x, K.toClosedSubmodule.toSubmodule.starProjection x =
          realProjLinearPart K.toClosedSubmodule x + B x) ∧
        (∀ x, B (realProjLinearPart K.toClosedSubmodule x) =
          B x - realProjLinearPart K.toClosedSubmodule (B x)) ∧
        ∀ x, B (B x) = realProjLinearPart K.toClosedSubmodule x -
          realProjLinearPart K.toClosedSubmodule (realProjLinearPart K.toClosedSubmodule x) := by
  sorry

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

end CftAnyons
