/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # The gate between two unitaries to two copies

For unitaries `V` and `V'` from a space to two copies of it, the gate `V' V*` takes `V a V*` to
`V' a V'*` for every operator `a`. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The gate `V' V*` from `V` to `V'`. `db: transition-gate` -/
noncomputable def transitionGate (V V' : H ≃ₗᵢ[ℂ] H ⊗̂ H) : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
  Unitary.linearIsometryEquiv.symm (V.symm.trans V')

/-- The gate on vectors. `db: transition-gate` -/
theorem transitionGate_apply (V V' : H ≃ₗᵢ[ℂ] H ⊗̂ H) (z : H ⊗̂ H) :
    (transitionGate V V' : H ⊗̂ H →L[ℂ] H ⊗̂ H) z = V' (V.symm z) := rfl

/-- The gate from a unitary to itself is the identity. `db: transition-gate` -/
@[simp] theorem transitionGate_self (V : H ≃ₗᵢ[ℂ] H ⊗̂ H) : transitionGate V V = 1 := by
  ext z
  simp [transitionGate_apply]

/-- Example: the gate from `V` to `V` followed by the flip is the flip. -/
example (V : H ≃ₗᵢ[ℂ] H ⊗̂ H) (x y : H) :
    (transitionGate V (V.trans HilbertTensor.comm) : H ⊗̂ H →L[ℂ] H ⊗̂ H)
      (HilbertTensor.tmul x y) = HilbertTensor.tmul y x := by
  simp [transitionGate_apply]

end CftAnyons
