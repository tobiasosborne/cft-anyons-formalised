/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.ZModAddChar
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Plane waves in a family of vectors indexed by a ring

For vectors `v j` indexed by `j : ZMod n`, the plane wave of momentum one is
`∑ j, e^{-2πij/n} v j`. For an orthonormal family its squared norm is `n`, and it is an eigenvector
with eigenvalue `e^{2πi/n}` of every linear map that sends `v j` to `v (j + 1)`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ZMod

variable {n : ℕ} [NeZero n] {E : Type*}

/-- The squared norm of the plane wave in an orthonormal family. -/
theorem inner_sum_stdAddChar_neg_smul [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ZMod n → E} (hv : Orthonormal ℂ v) :
    ⟪∑ j, stdAddChar (-j) • v j, ∑ j, stdAddChar (-j) • v j⟫_ℂ = n := by
  have hc (j : ZMod n) : starRingEnd ℂ (stdAddChar (-j)) * stdAddChar (-j) = 1 := by
    rw [Complex.conj_mul', norm_stdAddChar]
    norm_num
  rw [hv.inner_sum]
  simp only [hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

/-- The plane wave is an eigenvector of the shift `v j ↦ v (j + 1)`. -/
theorem map_sum_stdAddChar_neg_smul [AddCommGroup E] [Module ℂ E] {F : Type*} [FunLike F E E]
    [LinearMapClass F ℂ E E] (S : F) {v : ZMod n → E} (hS : ∀ j, S (v j) = v (j + 1)) :
    S (∑ j, stdAddChar (-j) • v j) = stdAddChar (1 : ZMod n) • ∑ j, stdAddChar (-j) • v j := by
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun j ↦ ?_
  rw [_root_.map_smul, hS, smul_smul, ← AddChar.map_add_eq_mul, Equiv.coe_addRight]
  congr 2
  ring

end ZMod
