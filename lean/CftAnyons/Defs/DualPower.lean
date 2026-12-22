/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorPower
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Nested dual powers

The dual of `Y^k = Y ⊗ Y^(k-1)` for the nested solution of the conjugate equations is the power of
`Y'` nested to the left.

## Main definitions

* `CategoryTheory.dualPow`: the left-nested power.
* `CategoryTheory.tensorPowExactPairing`: the nested pairing of `Y^k` with it.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Left-nested powers in a monoidal category, `D'^(0) = 1`, `D'^(k+1) = D'^(k) ⊗ D'`.
`db: dual-power` -/
def dualPow (D' : C) : ℕ → C
  | 0 => 𝟙_ C
  | k + 1 => dualPow D' k ⊗ D'

/-- The nested pairing of `Y^k` with the dual power of `Y'`. It is not an instance: every statement
names it. `db: tensor-power-pairing` -/
@[implicit_reducible]
def tensorPowExactPairing (Y Y' : C) [ExactPairing Y Y'] :
    (k : ℕ) → ExactPairing (tensorPow Y k) (dualPow Y' k)
  | 0 => exactPairingUnit
  | k + 1 => letI := tensorPowExactPairing Y Y' k
    ExactPairing.tensor (X₁ := Y) (X₂ := tensorPow Y k)

end CategoryTheory
