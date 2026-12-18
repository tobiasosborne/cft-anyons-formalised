/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Lemmas

/-! # Integer period indices -/

@[expose] public section

namespace Int

private theorem indexForm_unique {n : ℕ} [NeZero n] {r : Fin n} {m : ℤ} :
    (↑(r : ℕ) + (n : ℤ) * m) / n = m ∧ (↑(r : ℕ) + (n : ℤ) * m) % n = r.val := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  exact (Int.ediv_emod_unique'' hn.ne').2
    ⟨rfl, by exact_mod_cast Nat.zero_le r.val, by rw [abs_of_pos hn]; exact_mod_cast r.isLt⟩

/-- Euclidean division into a residue in `Fin n` and an integer period index. -/
def periodEquiv (n : ℕ) [NeZero n] : ℤ ≃ Fin n × ℤ where
  toFun x := (⟨(x % n).toNat, by
    have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
    have ht := Int.emod_lt_of_pos x hn
    omega⟩, x / n)
  invFun rm := (rm.1 : ℕ) + (n : ℤ) * rm.2
  left_inv x := by
    have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
    change (((x % n).toNat : ℕ) : ℤ) + (n : ℤ) * (x / n) = x
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'), Int.emod_add_mul_ediv]
  right_inv := by
    rintro ⟨r,m⟩
    exact Prod.ext (Fin.ext (by simp [indexForm_unique (r := r) (m := m)]))
      (indexForm_unique (r := r) (m := m)).1

end Int
