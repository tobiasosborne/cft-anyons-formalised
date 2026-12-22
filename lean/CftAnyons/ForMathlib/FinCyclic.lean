/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic

/-! # Cyclic successors and predecessors in `Fin n` -/

@[expose] public section

namespace Fin

variable {n : ℕ} [NeZero n]

/-- The value of the cyclic successor. Auxiliary to `db: next-cut`. -/
theorem val_add_one_eq_ite (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.val + 1 = n by omega, Nat.mod_self]

/-- The cyclic successor of the last element is `0`. Auxiliary to `db: next-cut`. -/
theorem add_one_eq_zero_of_not_lt {i : Fin n} (h : ¬i.val + 1 < n) : i + 1 = 0 :=
  Fin.ext (by rw [val_add_one_eq_ite, ite_eq_right h, Fin.val_zero])

/-- For `n ≥ 2` the cyclic predecessor of an element is another element.
Auxiliary to `db: pasted-representation`. -/
theorem sub_one_ne_self (hn : 2 ≤ n) (i : Fin n) : i - 1 ≠ i := fun h ↦ by
  have h₁ := congrArg Fin.val (sub_eq_self.1 h)
  rw [Fin.coe_ofNat_eq_mod, Fin.val_zero, Nat.mod_eq_of_lt hn] at h₁
  exact one_ne_zero h₁

/-- For even `n` cyclic neighbours have different parities.
Auxiliary to `module: cut-change.round`. -/
theorem val_sub_one_mod_two (hn : Even n) (i : Fin n) : (i - 1).val % 2 = (i.val + 1) % 2 := by
  have h := val_add_one_eq_ite (i - 1)
  rw [sub_add_cancel] at h
  obtain ⟨m, hm⟩ := hn
  split_ifs at h <;> omega

end Fin
