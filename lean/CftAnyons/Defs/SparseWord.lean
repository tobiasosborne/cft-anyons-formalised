/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Sparse words on a ring

A sparse word has one spin letter per block, always at the same offset.
-/

@[expose] public section

namespace CftAnyons

/-- The word with letter `x j` at each position `s + j * R` and blanks elsewhere.
`db: sparse-word` -/
def sparseWord {n R : ℕ} {V : Type*} (s : Fin R) (x : Fin n → V) :
    Fin (n * R) → Option V := fun t ↦
  let (j, r) := (finProdFinEquiv (m := n) (n := R)).symm t
  if r = s then some (x j) else none

end CftAnyons
