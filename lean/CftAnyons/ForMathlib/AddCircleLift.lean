/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Real lifts of points of the unit circle -/

@[expose] public section

namespace UnitAddCircle

/-- Every point of the circle has a lift with the same distance to zero.
Auxiliary to `module: grid-cut-law.anchor`. -/
theorem exists_lift_abs_eq (u : UnitAddCircle) :
    ∃ δ : ℝ, (δ : UnitAddCircle) = u ∧ |δ| = ‖u‖ := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨a - round a, ?_, (UnitAddCircle.norm_eq (x := a)).symm⟩
  have h₀ : ((round a : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round a, by simp⟩
  rw [AddCircle.coe_sub, h₀, sub_zero]

/-- Two lifts of one point of the circle differ by an integer.
Auxiliary to `module: pasted-locality.shift`. -/
theorem exists_int_of_coe_eq {s t : ℝ} (h : (s : UnitAddCircle) = t) : ∃ c : ℤ, s = t + c := by
  obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h.symm)
  exact ⟨c, by rw [zsmul_eq_mul, mul_one] at hc; linarith⟩

end UnitAddCircle
