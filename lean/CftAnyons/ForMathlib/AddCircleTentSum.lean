/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sum of a tent function over a grid of the circle

The tent of half-width `s / L` and height one on the circle of length one is
`u ↦ max 0 (1 - ‖u‖ / (s / L))`. If it fits into the circle, its sum over every translate of the
grid of the multiples of `1 / L` is `s`. -/

@[expose] public section

namespace ZMod

variable {L s : ℕ}

/-- The residues of `-s, …, s - 1` modulo `L` are distinct if `2 * s ≤ L`. -/
private theorem injective_window (hsL : 2 * s ≤ L) :
    Function.Injective fun i : Fin (2 * s) ↦ (((i.val : ℤ) - s : ℤ) : ZMod L) := fun i j h ↦ by
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).1 h
  have hi := i.2
  have hj := j.2
  have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

variable [NeZero L]

private theorem toAddCircle_intCast_add (n : ℤ) (θ : ℝ) :
    toAddCircle (n : ZMod L) + ((θ / L : ℝ) : UnitAddCircle) =
      (((n + θ) / L : ℝ) : UnitAddCircle) := by
  rw [toAddCircle_intCast, ← AddCircle.coe_add, add_div]

/-- A grid point inside the tent has a representative in `-s, …, s - 1`. -/
private theorem mem_window {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ < 1) {j : ZMod L}
    (h : ‖toAddCircle j + ((θ / L : ℝ) : UnitAddCircle)‖ < s / L) :
    j ∈ Set.range fun i : Fin (2 * s) ↦ (((i.val : ℤ) - s : ℤ) : ZMod L) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
  rw [toAddCircle_intCast_add, UnitAddCircle.norm_eq] at h
  set k := round ((n + θ) / L : ℝ)
  have hk : |(n - L * k : ℝ) + θ| < s := by
    have : ((n - L * k : ℝ) + θ) = ((n + θ) / L - k) * L := by field_simp; ring
    rw [this, abs_mul, abs_of_pos hL]
    exact (lt_div_iff₀ hL).1 h
  obtain ⟨h₂, h₃⟩ := abs_lt.1 hk
  have h₄ : -(s : ℤ) - 1 < n - L * k := by
    have : (-(s : ℝ) - 1) < n - L * k := by linarith
    exact_mod_cast this
  have h₅ : n - L * k < s := by
    have : (n - L * k : ℝ) < s := by linarith
    exact_mod_cast this
  refine ⟨⟨(n - L * k + s).toNat, by omega⟩, ?_⟩
  simp only [Int.toNat_of_nonneg (by omega : 0 ≤ n - L * k + s)]
  push_cast
  simp

/-- The sum of the tent for a translation by less than one step of the grid. -/
private theorem sum_tent_of_fract (hs : 0 < s) (hsL : 2 * s ≤ L) {θ : ℝ} (h₀ : 0 ≤ θ)
    (h₁ : θ < 1) :
    ∑ j : ZMod L, max 0 (1 - ‖toAddCircle j + ((θ / L : ℝ) : UnitAddCircle)‖ / (s / L)) = s := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsL' : 2 * (s : ℝ) ≤ L := by exact_mod_cast hsL
  rw [← Fintype.sum_of_injective _ (injective_window hsL)
    (fun i ↦ 1 - |(i.val : ℝ) - s + θ| / s) _ (fun j hj ↦ ?_) fun i ↦ ?_]
  · rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ 1 - |(i : ℝ) - s + θ| / s), two_mul,
      Finset.sum_range_add, ← Finset.sum_add_distrib]
    trans ∑ _i ∈ Finset.range s, (1 : ℝ)
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi : (i : ℝ) + 1 ≤ s := by exact_mod_cast Finset.mem_range.1 hi
      push_cast
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      field_simp
      ring
    · simp
  · exact max_eq_left (sub_nonpos.2 ((one_le_div (by positivity)).2
      (not_lt.1 fun h ↦ hj (mem_window h₀ h₁ h))))
  · have hi : (i.val : ℝ) + 1 ≤ 2 * s := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have habs : |(i.val : ℝ) - s + θ| ≤ s := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [toAddCircle_intCast_add]
    push_cast
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2, abs_div, abs_of_pos hL,
      div_div_div_cancel_right₀ hL.ne', max_eq_right]
    · exact sub_nonneg.2 ((div_le_one hs').2 habs)
    · rw [abs_div, abs_of_pos hL, abs_one, div_le_div_iff₀ hL two_pos]
      linarith

/-- The tent of height one and half-width `s / L ≤ 1 / 2` on the circle of length one has the sum
`s` over every translate of the grid of the multiples of `1 / L`. -/
theorem sum_tent_toAddCircle_add (hs : 0 < s) (hsL : 2 * s ≤ L) (t : UnitAddCircle) :
    ∑ j : ZMod L, max 0 (1 - ‖toAddCircle j + t‖ / (s / L)) = s := by
  have hL : (L : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hx : (x : UnitAddCircle) = toAddCircle ((⌊x * L⌋ : ℤ) : ZMod L) +
      ((Int.fract (x * L) / L : ℝ) : UnitAddCircle) := by
    rw [toAddCircle_intCast_add, Int.floor_add_fract, mul_div_cancel_right₀ _ hL]
  have h := sum_tent_of_fract hs hsL (Int.fract_nonneg (x * L)) (Int.fract_lt_one (x * L))
  rw [← Equiv.sum_comp (Equiv.addRight ((⌊x * L⌋ : ℤ) : ZMod L))] at h
  simpa only [Equiv.coe_addRight, map_add, add_assoc, ← hx] using h

end ZMod
