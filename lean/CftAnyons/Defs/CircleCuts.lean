/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cuts of the circle in cyclic order

Positions are in turns, so the cut after the last one is the first cut one turn later. -/

@[expose] public section

namespace CftAnyons

/-- The cut after `i` in cyclic order, one turn further after the last cut. `db: next-cut` -/
def nextCut {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val + 1 < n then x (i + 1) else x 0 + 1

/-- Cuts `x i` in cyclic order in one turn, with radii `r i < 1 / 8` for which the closed middles
`[x i - r i, x i + r i]` are disjoint. `db: circle-cuts` -/
structure IsCircleCuts {n : ℕ} [NeZero n] (x r : Fin n → ℝ) : Prop where
  /-- The radii are positive. -/
  pos : ∀ i, 0 < r i
  /-- The middles stay inside the shoulders of length `1 / 8` of a two-copy transition. -/
  small : ∀ i, r i < 1 / 8
  /-- Between two consecutive middles there is a core of positive length. -/
  gap : ∀ i, x i + r i < nextCut x i - r (i + 1)

variable {n : ℕ} [NeZero n]

/-- The cut after the cut before `i` is the cut `i`, up to a full turn. `db: next-cut` -/
theorem nextCut_sub_one (x : Fin n → ℝ) (i : Fin n) :
    nextCut x (i - 1) = x i ∨ nextCut x (i - 1) = x i + 1 := by
  unfold nextCut
  split_ifs with h
  · exact Or.inl (by rw [sub_add_cancel])
  · refine Or.inr ?_
    have h₀ : i - 1 + 1 = 0 := by
      apply Fin.ext
      have := (i - 1).isLt
      rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Fin.val_zero,
        show (i - 1).val + 1 = n by omega, Nat.mod_self]
    rw [← h₀, sub_add_cancel]

/-- The equidistant cuts `i / n` with radii `1 / (8 n)`, for `n ≥ 2`. -/
example (hn : 2 ≤ n) :
    IsCircleCuts (fun i : Fin n ↦ (i.val : ℝ) / n) (fun _ ↦ 1 / (8 * n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (1 : ℝ) / (8 * n) = 1 / 8 * (1 / n) := by field_simp
  have hp : (0 : ℝ) < 1 / n := by positivity
  have hh : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn'
  refine ⟨fun _ ↦ by positivity, fun _ ↦ by rw [hd]; linarith, fun i ↦ ?_⟩
  have hnext : nextCut (fun i : Fin n ↦ (i.val : ℝ) / n) i = (i.val : ℝ) / n + 1 / n := by
    simp only [nextCut]
    split_ifs with h
    · rw [Fin.val_add_one_of_lt' h]
      push_cast
      ring
    · have hi : (i.val : ℝ) + 1 = n := by exact_mod_cast (show i.val + 1 = n by omega)
      rw [← add_div, hi, div_self (by positivity)]
      simp
  rw [hnext, hd]
  linarith

end CftAnyons
