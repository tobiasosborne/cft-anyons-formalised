/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # The value of `finRotate` as a remainder -/

@[expose] public section

/-- Rotation by one adds one modulo `n`. Unlike `coe_finRotate` this is stated for every `n`.
Auxiliary to `module: sparse-prefixes.shift`. -/
theorem val_finRotate {n : ℕ} (i : Fin n) : (finRotate n i : ℕ) = (i + 1) % n := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- Rotation by one moves every element of `Fin n` for `n ≥ 2`. -/
theorem finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_finRotate] at h'
  rcases Nat.lt_or_ge ((i : ℕ) + 1) n with hi | hi
  · rw [Nat.mod_eq_of_lt hi] at h'
    omega
  · rw [show (i : ℕ) + 1 = n by omega, Nat.mod_self] at h'
    omega

/-- The power `a` of the rotation adds `a` modulo `n`. -/
theorem val_finRotate_pow {n : ℕ} (a : ℕ) (j : Fin n) :
    ((finRotate n ^ a : Equiv.Perm (Fin n)) j : ℕ) = (j.val + a) % n := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod]
    rfl
