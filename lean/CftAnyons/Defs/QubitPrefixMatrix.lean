/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic

/-! # Matrix operators on the first qubits -/

@[expose] public section

namespace CftAnyons

/-- A matrix on the first qubits extended by the identity on the remaining qubits.
`db: qubit-prefix-matrix` -/
noncomputable def qubitPrefixMatrix {n k : ℕ} (h : k ≤ n)
    (a : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y ↦ if ∀ j : Fin n, k ≤ j.val → x j = y j then
    a (x ∘ Fin.castLE h) (y ∘ Fin.castLE h)
  else 0

end CftAnyons
