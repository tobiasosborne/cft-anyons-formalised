/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Places on a finer grid

A ring of `n` bins with `g` places in each bin is refined to a ring of `m = 2 n` bins with `g'`
places each. If `2 g' = M g`, every coarse place has `M` fine places. -/

@[expose] public section

namespace CftAnyons

/-- The fine place number `c` above the coarse place `(j, o)`. The coarse place has the number
`j g + o`, the fine place the number `M (j g + o) + c`, and bin and offset are read off by division
with remainder by `g'`. `db: child-place` -/
def childPlace {n g g' M : ℕ} (m : ℕ) (hg : 2 * g' = M * g) (p : ZMod n × Fin g) (c : Fin M) :
    ZMod m × Fin g' :=
  (((M * (p.1.val * g + p.2.val) + c.val) / g' : ℕ),
    ⟨(M * (p.1.val * g + p.2.val) + c.val) % g', Nat.mod_lt _ (by
      have := Nat.mul_pos (Fin.pos c) (Fin.pos p.2)
      omega)⟩)

/-- The number of a child place among all fine places. It determines the child place.
`db: child-place` -/
theorem childPlace_number {n m g g' M : ℕ} [NeZero n] (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (p : ZMod n × Fin g) (c : Fin M) :
    (childPlace m hg p c).1.val * g' + (childPlace m hg p c).2.val =
      M * (p.1.val * g + p.2.val) + c.val := by
  have hc := c.isLt
  have ho := p.2.isLt
  have hj := p.1.val_lt
  have h₁ : p.1.val * g + p.2.val + 1 ≤ n * g := by nlinarith
  have h₂ : M * (p.1.val * g + p.2.val) + c.val < m * g' := by
    have h₃ : m * g' = M * (n * g) := by
      rw [hm, mul_right_comm, hg]
      ring
    rw [h₃]
    nlinarith
  rw [childPlace, ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (h₂.trans_eq (mul_comm _ _)))]
  exact Nat.div_add_mod' _ _

/-- Example: two bins with two places each, refined to four bins with three places each. The place 1
of bin 1 has the three fine places of bin 3. -/
example : ∀ c : Fin 3, childPlace (n := 2) (g := 2) (g' := 3) 4 rfl (1, 1) c = (3, c) := by
  decide

end CftAnyons
