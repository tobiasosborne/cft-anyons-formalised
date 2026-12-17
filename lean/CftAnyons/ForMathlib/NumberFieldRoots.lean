/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Roots of all orders in a number field

## Main results

* `NumberField.finite_setOf_exists_pow_eq`: an element of a number field has only finitely many
  roots, of all orders together, in the field.
-/

public section

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- In a number field, the elements `y` satisfying `y ^ n = x` for some positive natural exponent
form a finite set. Multiplying them all by one nonzero integer gives integral elements with
uniformly bounded conjugates. -/
theorem finite_setOf_exists_pow_eq (x : K) : {y : K | ∃ n : ℕ, n ≠ 0 ∧ y ^ n = x}.Finite := by
  obtain ⟨a, ha, hax⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ x))
  -- A bound for the conjugates of `x`.
  obtain ⟨B, hB⟩ := Finite.bddAbove_range fun φ : K →+* ℂ ↦ ‖φ x‖
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  refine ((Embeddings.finite_of_norm_le K ℂ (‖(a : ℂ)‖ * max 1 B)).preimage
    (mul_right_injective₀ ha').injOn).subset ?_
  rintro y ⟨n, hn, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨.of_pow m.succ_pos ?_, fun φ ↦ ?_⟩
  · have : ((a : K) * y) ^ (m + 1) = a ^ m • (a • y ^ (m + 1)) := by
      simp only [zsmul_eq_mul, Int.cast_pow]
      ring
    rw [this]
    exact hax.smul (a ^ m)
  · rw [map_mul, map_intCast, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_total ‖φ y‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · refine (le_self_pow₀ h hn).trans (le_trans ?_ (le_max_right _ _))
      rw [← norm_pow, ← map_pow]
      exact hB ⟨φ, rfl⟩

end NumberField
