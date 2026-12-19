/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Basic identities for the standard cyclic character -/

@[expose] public section

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- The standard cyclic character has unit norm. -/
@[simp] theorem norm_stdAddChar (q : ZMod N) : ‖stdAddChar q‖ = 1 :=
  Circle.norm_coe _

/-- Negating the index of the standard cyclic character conjugates its value. -/
@[simp] theorem star_stdAddChar (q : ZMod N) : star (stdAddChar q) = stdAddChar (-q) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

/-- Doubling an integer index in the doubled ring recovers the character of the coarse ring. -/
theorem stdAddChar_two_mul_intCast (k : ℤ) :
    stdAddChar (N := 2 * N) ((2 * k : ℤ) : ZMod (2 * N)) = stdAddChar (k : ZMod N) := by
  rw [stdAddChar_coe, stdAddChar_coe]
  push_cast
  congr 1
  ring_nf

/-- The character at the halfway site of an even ring is minus one. -/
@[simp] theorem stdAddChar_half : stdAddChar (N : ZMod (2 * N)) = -1 := by
  rw [← Int.cast_natCast, stdAddChar_coe, ← Complex.exp_pi_mul_I]
  push_cast
  congr 1
  field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast NeZero.ne N]

/-- The real part of the cyclic character on a product of an integer and a site. -/
theorem re_stdAddChar_intCast_mul (d : ℤ) (q : ZMod N) :
    (stdAddChar ((d : ZMod N) * q)).re = Real.cos (d * (2 * Real.pi * q.val / N)) := by
  have harg :
      (2 * Real.pi * Complex.I * ((d * (q.val : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
        ((d * (2 * Real.pi * q.val / N) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  conv_lhs =>
    rw [← natCast_zmod_val q, ← Int.cast_natCast, ← Int.cast_mul, stdAddChar_coe]
  rw [harg, Complex.exp_ofReal_mul_I_re]

end ZMod
