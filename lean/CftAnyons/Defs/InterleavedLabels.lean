/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Labels after one insertion in every cell

If one new cut is inserted in every cell, the old cut `i` gets the label `2 i` and the new cut of
cell `i` the label `2 i + 1`. Labels are cyclic. The successor of `2 i + 1` is `2 (i + 1)`, also in
the last cell. -/

@[expose] public section

namespace CftAnyons

variable {n : ℕ}

/-- The label `2 i` of the old cut `i`. `db: even-label` -/
def evenLabel : Fin n ↪ Fin (2 * n) :=
  ⟨fun i ↦ ⟨2 * i.val, by omega⟩, fun i j h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

/-- The label `2 i + 1` of the new cut in cell `i`. `db: odd-label` -/
def oddLabel : Fin n ↪ Fin (2 * n) :=
  ⟨fun i ↦ ⟨2 * i.val + 1, by omega⟩, fun i j h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

/-- The list with the entries of `u` at the even labels and those of `v` at the odd labels.
`db: interleave` -/
def interleave {α : Type*} (u v : Fin n → α) (m : Fin (2 * n)) : α :=
  if m.val % 2 = 0 then u ⟨m.val / 2, by omega⟩ else v ⟨m.val / 2, by omega⟩

/-- The value of an even label. `db: even-label` -/
theorem val_evenLabel (i : Fin n) : (evenLabel i).val = 2 * i.val := rfl

/-- The value of an odd label. `db: odd-label` -/
theorem val_oddLabel (i : Fin n) : (oddLabel i).val = 2 * i.val + 1 := rfl

/-- The entries at even labels. `db: interleave` -/
@[simp] theorem interleave_evenLabel {α : Type*} (u v : Fin n → α) (i : Fin n) :
    interleave u v (evenLabel i) = u i := by
  unfold interleave
  rw [ite_eq_left (by rw [val_evenLabel]; omega)]
  exact congrArg u (Fin.ext (by change (evenLabel i).val / 2 = i.val; rw [val_evenLabel]; omega))

/-- The entries at odd labels. `db: interleave` -/
@[simp] theorem interleave_oddLabel {α : Type*} (u v : Fin n → α) (i : Fin n) :
    interleave u v (oddLabel i) = v i := by
  unfold interleave
  rw [ite_eq_right (by rw [val_oddLabel]; omega)]
  exact congrArg v (Fin.ext (by change (oddLabel i).val / 2 = i.val; rw [val_oddLabel]; omega))

/-- Every label is even or odd. `db: even-label`, `db: odd-label` -/
theorem eq_evenLabel_or_oddLabel (m : Fin (2 * n)) :
    (∃ i, m = evenLabel i) ∨ ∃ i, m = oddLabel i := by
  rcases Nat.mod_two_eq_zero_or_one m.val with h | h
  · exact Or.inl ⟨⟨m.val / 2, by omega⟩, Fin.ext (by rw [val_evenLabel]; dsimp only; omega)⟩
  · exact Or.inr ⟨⟨m.val / 2, by omega⟩, Fin.ext (by rw [val_oddLabel]; dsimp only; omega)⟩

/-- No label is even and odd. `db: even-label`, `db: odd-label` -/
theorem evenLabel_ne_oddLabel (i j : Fin n) : evenLabel i ≠ oddLabel j := fun h ↦ by
  have := congrArg Fin.val h
  rw [val_evenLabel, val_oddLabel] at this
  omega

private theorem val_add_one {m : ℕ} [NeZero m] (a : Fin m) :
    (a + 1).val = if a.val + 1 < m then a.val + 1 else 0 := by
  rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a.val + 1 = m by omega, Nat.mod_self]

/-- The new cut of cell `i` follows the old cut `i`. `db: odd-label` -/
theorem evenLabel_add_one [NeZero n] (i : Fin n) : evenLabel i + 1 = oddLabel i := by
  apply Fin.ext
  rw [val_add_one, val_evenLabel, val_oddLabel, ite_eq_left (by omega)]

/-- The old cut `i + 1` follows the new cut of cell `i`, also in the last cell. `db: even-label` -/
theorem oddLabel_add_one [NeZero n] (i : Fin n) : oddLabel i + 1 = evenLabel (i + 1) := by
  apply Fin.ext
  rw [val_add_one, val_oddLabel, val_evenLabel, val_add_one]
  split_ifs <;> omega

/-- Example: two lists of length two. -/
example : interleave ![0, 2] ![1, 3] = ![0, 1, 2, 3] := by
  funext i
  fin_cases i <;> rfl

end CftAnyons
