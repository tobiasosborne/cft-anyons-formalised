/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Turn arithmetic of the angular collars

The turn endpoints of a run of cells enlarged by whole child groups, the outward rounding of an
interval to the parent grid, and the sum of the allowances over the later stages. -/

@[expose] public section

open Set

namespace CftAnyons

private theorem circleTurnPoint_add_int (t : ℝ) (q : ℤ) :
    circleTurnPoint (t + q) = circleTurnPoint t := by
  simp only [circleTurnPoint, mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]

/-- The arc of a run of cells, with its start given by any integer lift. -/
private theorem coe_cellArc_intCast (M L : ℕ) [NeZero M] (i : ℤ) (hpos : 0 < L) (hL : L < M) :
    (cellArc M L (i : ZMod M) hpos hL : Set (OnePoint ℝ)) =
      circleTurnPoint '' Ioo ((i : ℝ) / M) (((i : ℝ) + L) / M) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hv : (((i : ZMod M).val : ℕ) : ℝ) = (i : ℝ) - M * ((i / M : ℤ) : ℝ) := by
    have h : (((i : ZMod M).val : ℕ) : ℤ) = i - M * (i / M) := by
      rw [ZMod.val_intCast, Int.emod_def]
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
  have h₁ : (i : ℝ) / M = ((i : ZMod M).val : ℝ) / M + ((i / M : ℤ) : ℝ) := by
    rw [hv]; field_simp; ring
  have h₂ : ((i : ℝ) + L) / M =
      (((i : ZMod M).val + L : ℕ) : ℝ) / M + ((i / M : ℤ) : ℝ) := by
    rw [Nat.cast_add, hv]; field_simp; ring
  rw [h₁, h₂, ← image_add_const_Ioo, image_image]
  simp only [circleTurnPoint_add_int]
  rfl

/-- The open cell arc of the children of the parents `j, …, j + k - 1`, enlarged by `d` children
at each end, in turns. For `k = 0` it is the arc of the `2 * d` children around the parent
boundary `j`. `module: collar-arithmetic.arc` -/
theorem cellArc_collar (n s M k d : ℕ) [NeZero M] (j : ℤ) (hM : M = 2 * n * s)
    (hpos : 0 < s * (2 * k + 2 * d)) (hL : s * (2 * k + 2 * d) < M) :
    (cellArc M (s * (2 * k + 2 * d)) (((s : ℤ) * (2 * j - (d : ℤ)) : ℤ) : ZMod M) hpos hL :
      Set (OnePoint ℝ)) =
      circleTurnPoint ''
        Set.Ioo ((j : ℝ) / n - (d : ℝ) / (2 * n)) (((j : ℝ) + k) / n + (d : ℝ) / (2 * n)) := by
  have hM0 := NeZero.ne M
  have hn : (n : ℝ) ≠ 0 := by rintro h; simp_all
  have hs : (s : ℝ) ≠ 0 := by rintro h; simp_all
  rw [coe_cellArc_intCast]
  congr 2
  · rw [hM]; push_cast; field_simp
  · rw [hM]; push_cast; field_simp; ring

/-- Outward rounding of an interval to the parent grid, enlarged by `d` children at each end, costs
at most `(1 + d / 2) / n` turns per end. `module: collar-arithmetic.rounding` -/
theorem angularCollar_rounding (n depth width : ℕ) (hn : 0 < n) (a b : ℝ) (hab : a < b) :
    let l := ⌊(n : ℝ) * a⌋
    let r := ⌈(n : ℝ) * b⌉
    let d := depth * (width - 1)
    let c : ℝ := 1 + (d : ℝ) / 2
    l < r ∧ (l : ℝ) / n ≤ a ∧ b ≤ (r : ℝ) / n ∧
      a - c / n ≤ (l : ℝ) / n - (d : ℝ) / (2 * n) ∧
      (r : ℝ) / n + (d : ℝ) / (2 * n) ≤ b + c / n := by
  intro l r d c
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : (l : ℝ) ≤ n * a := Int.floor_le _
  have hl' : (n : ℝ) * a < l + 1 := Int.lt_floor_add_one _
  have hr : (n : ℝ) * b ≤ r := Int.le_ceil _
  have hr' : (r : ℝ) < n * b + 1 := Int.ceil_lt_add_one _
  have hc : c / n = 1 / n + (d : ℝ) / (2 * n) := by simp only [c]; field_simp
  have hla : a ≤ (l + 1) / n := (le_div_iff₀' hn').mpr hl'.le
  have hrb : ((r : ℝ) - 1) / n ≤ b := (div_le_iff₀' hn').mpr (by linarith)
  rw [add_div] at hla
  rw [sub_div] at hrb
  refine ⟨?_, (div_le_iff₀' hn').mpr hl, (le_div_iff₀' hn').mpr hr, ?_, ?_⟩
  · exact_mod_cast hl.trans_lt ((mul_lt_mul_of_pos_left hab hn').trans_le hr)
  · linarith
  · linarith

/-- On a doubling sequence of grids the allowances `c / n (k + j)` of the later stages sum to
`2 * c / n k`, which bounds every partial sum. If some `n k` is zero, all are, and every term is
zero by the convention for division by zero. `module: collar-arithmetic.tail` -/
theorem angularCollar_tail (n : ℕ → ℕ) (hdouble : ∀ k, n (k + 1) = 2 * n k)
    (c : ℝ) (hc : 0 ≤ c) (k : ℕ) :
    HasSum (fun j : ℕ ↦ c / (n (k + j) : ℝ)) (2 * c / (n k : ℝ)) ∧
      ∀ m : ℕ, (∑ j ∈ Finset.range m, c / (n (k + j) : ℝ)) ≤ 2 * c / (n k : ℝ) := by
  have hpow (j : ℕ) : n (k + j) = 2 ^ j * n k := by
    induction j with
    | zero => simp
    | succ j ih => rw [← Nat.add_assoc, hdouble, ih, pow_succ]; ring
  have hsum : HasSum (fun j : ℕ ↦ c / (n (k + j) : ℝ)) (2 * c / (n k : ℝ)) := by
    convert hasSum_geometric_two.mul_left (c / (n k : ℝ)) using 1
    · funext j
      rw [hpow]; push_cast
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, mul_comm]
    · ring
  exact ⟨hsum, fun m ↦ sum_le_hasSum _ (fun j _ ↦ by positivity) hsum⟩

end CftAnyons
