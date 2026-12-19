/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Bell-pair vectors in qubit coordinates -/

@[expose] public section

namespace CftAnyons

/-- The state pairing each qubit with its reverse index, with the fixed qubit set to zero.
`db: bell-pair-vector` -/
noncomputable def bellPairs (n : ℕ) : EuclideanSpace ℂ (Fin n → Fin 2) :=
  WithLp.toLp 2 fun x ↦
    if (∀ j, x j = x (Fin.rev j)) ∧ (∀ j, j = Fin.rev j → x j = 0) then
      (2 : ℂ) ^ (↑(-(↑(n / 2) : ℝ) / 2) : ℂ)
    else 0

end CftAnyons
