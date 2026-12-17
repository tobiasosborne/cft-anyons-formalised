/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # The value of `finRotate` as a remainder -/

@[expose] public section

/-- Rotation by one adds one modulo `n`. Unlike `coe_finRotate` this is stated for every `n`.
Auxiliary to `module: sparse-prefixes.shift`. -/
theorem val_finRotate {n : ℕ} (i : Fin n) : (finRotate n i : ℕ) = (i + 1) % n := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
