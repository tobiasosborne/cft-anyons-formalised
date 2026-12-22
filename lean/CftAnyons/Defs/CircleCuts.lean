/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.InterleavedLabels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
import CftAnyons.ForMathlib.FinCyclic
import Mathlib.Algebra.BigOperators.Fin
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
    rw [← Fin.add_one_eq_zero_of_not_lt h, sub_add_cancel]

/-- The next cut is the cut `i + 1` up to a full turn. `db: next-cut` -/
theorem nextCut_eq_or (x : Fin n → ℝ) (i : Fin n) :
    nextCut x i = x (i + 1) ∨ nextCut x i = x (i + 1) + 1 := by
  simpa using nextCut_sub_one x (i + 1)

/-- Displaced cuts have displaced next cuts, also at the seam. `db: next-cut` -/
theorem nextCut_eq_add (x x' : Fin n → ℝ) (i : Fin n) :
    nextCut x' i = nextCut x i + (x' (i + 1) - x (i + 1)) := by
  unfold nextCut
  split_ifs with h
  · ring
  · rw [Fin.add_one_eq_zero_of_not_lt h]; ring

/-- The cut after `i`, read on the circle, is the cut `i + 1`, also after the last cut.
`db: next-cut` -/
theorem coe_nextCut (x : Fin n → ℝ) (i : Fin n) : (nextCut x i : UnitAddCircle) = x (i + 1) := by
  rcases nextCut_eq_or x i with h | h <;> simp [h]

/-- The gaps between the cuts add up to one turn. `db: next-cut` -/
theorem sum_nextCut_sub (x : Fin n → ℝ) : ∑ i, (nextCut x i - x i) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have h₁ (j : Fin m) : nextCut x j.castSucc = x j.succ := by
    rw [nextCut, ite_eq_left (by simp)]
    exact congrArg x (Fin.ext (Fin.val_add_one_of_lt' (by simp)))
  have h₂ : nextCut x (Fin.last m) = x 0 + 1 := by rw [nextCut, ite_eq_right (by simp)]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc (fun i ↦ nextCut x i), Fin.sum_univ_succ x, h₂]
  simp only [h₁]
  ring

/-- The gaps of `m` equidistant cuts are `1 / m`. `db: next-cut` -/
theorem nextCut_equidistant {m : ℕ} [NeZero m] (i : Fin m) :
    nextCut (fun i : Fin m ↦ (i.val : ℝ) / m) i - (i.val : ℝ) / m = 1 / m := by
  have hm : (m : ℝ) ≠ 0 := NeZero.ne _
  simp only [nextCut]
  split_ifs with h
  · rw [Fin.val_add_one_of_lt' h]
    push_cast
    ring
  · have hi : (i.val : ℝ) + 1 = m := by exact_mod_cast (show i.val + 1 = m by omega)
    rw [sub_eq_iff_eq_add, ← add_div, add_comm (1 : ℝ), hi, div_self hm]
    simp

/-- If every gap is less than `1 / k` turns, there are more than `k` cuts. `db: next-cut` -/
theorem lt_of_nextCut_sub_lt (x : Fin n → ℝ) {k : ℕ} (hk : 0 < k)
    (h : ∀ i, nextCut x i - x i < 1 / k) : k < n := by
  have h₁ : ∑ i, (nextCut x i - x i) < ∑ _i : Fin n, (1 / k : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun i _ ↦ h i
  rw [sum_nextCut_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div, one_lt_div (by exact_mod_cast hk)] at h₁
  exact_mod_cast h₁

/-- The cut after an old cut is the cut inserted after it. `db: next-cut` -/
theorem CircleNet.nextCut_evenLabel (x y : Fin n → ℝ) (i : Fin n) : nextCut (interleave x y)
    (evenLabel i) = y i := by
  unfold nextCut
  rw [ite_eq_left (by rw [val_evenLabel]; omega), evenLabel_add_one, interleave_oddLabel]

/-- The cut after an inserted cut is the next old one, also at the seam. `db: next-cut` -/
theorem CircleNet.nextCut_oddLabel (x y : Fin n → ℝ) (i : Fin n) :
    nextCut (interleave x y) (oddLabel i) = nextCut x i := by
  unfold nextCut
  rw [oddLabel_add_one, interleave_evenLabel, show (0 : Fin (2 * n)) = evenLabel 0 from Fin.ext (by
    rw [val_evenLabel, Fin.val_zero, Fin.val_zero]), interleave_evenLabel, val_oddLabel]
  split_ifs <;> first | rfl | omega

namespace IsCircleCuts

variable {x r : Fin n → ℝ}

/-- Circle cuts are in cyclic order. `db: circle-cuts` -/
theorem lt_nextCut (hx : IsCircleCuts x r) (i : Fin n) : x i < nextCut x i := by
  linarith [hx.gap i, hx.pos i, hx.pos (i + 1)]

/-- A core ends before every later middle begins. `db: circle-cuts` -/
theorem core_le (hx : IsCircleCuts x r) {i j : Fin n} (hij : i < j) :
    nextCut x i - r (i + 1) ≤ x j - r j := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ k ih =>
    let k' : Fin n := ⟨k, by omega⟩
    have hk : k' + 1 = ⟨k + 1, hj⟩ := Fin.ext (Fin.val_add_one_of_lt' hj)
    have hc : nextCut x k' - r (k' + 1) = x ⟨k + 1, hj⟩ - r ⟨k + 1, hj⟩ := by
      rw [nextCut, ite_eq_left (by exact hj), hk]
    rcases (Nat.lt_succ_iff_lt_or_eq.1 hij : i.val < k ∨ i.val = k) with h | h
    · linarith [ih (by omega) h, hx.gap k', hx.pos k']
    · rw [show i = k' from Fin.ext h, hc]

/-- Every middle begins after the middle of the cut `0` begins. `db: circle-cuts` -/
theorem zero_le (hx : IsCircleCuts x r) (i : Fin n) : x 0 - r 0 ≤ x i - r i := by
  rcases eq_or_ne i 0 with rfl | h
  · rfl
  · linarith [hx.core_le (Fin.pos_iff_ne_zero.2 h), hx.gap 0, hx.pos 0]

/-- Every core ends before the middle of the cut `0` begins again. `db: circle-cuts` -/
theorem core_le_turn (hx : IsCircleCuts x r) (i : Fin n) :
    nextCut x i - r (i + 1) ≤ x 0 - r 0 + 1 := by
  have hn := NeZero.pos n
  let l : Fin n := ⟨n - 1, by omega⟩
  have hl : l + 1 = 0 := by
    exact Fin.add_one_eq_zero_of_not_lt (by change ¬n - 1 + 1 < n; omega)
  have hc : nextCut x l - r (l + 1) = x 0 - r 0 + 1 := by
    rw [nextCut, ite_eq_right (by change ¬n - 1 + 1 < n; omega), hl]
    ring
  rcases (show i.val < n - 1 ∨ i.val = n - 1 by omega) with h | h
  · linarith [hx.core_le (show i < l from h), hx.gap l, hx.pos l]
  · rw [show i = l from Fin.ext h, hc]

end IsCircleCuts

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
