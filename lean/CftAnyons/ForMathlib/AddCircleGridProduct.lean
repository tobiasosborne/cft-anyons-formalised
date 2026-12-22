/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.FieldSimp

/-! # A grid of the circle as a grid of cells with places

The points `j / n + o / (n * g)` with `j` modulo `n` and `o < g` are the multiples of `1 / (n * g)`,
each once. -/

@[expose] public section

namespace ZMod

variable {n g : ℕ} [NeZero n]

private theorem bijective_place [NeZero g] :
    Function.Bijective fun p : ZMod n × Fin g ↦ ((g * p.1.val + p.2.val : ℕ) : ZMod (n * g)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p p' h ↦ ?_, by simp [ZMod.card]⟩
  have hlt (p : ZMod n × Fin g) : g * p.1.val + p.2.val < n * g :=
    calc g * p.1.val + p.2.val < g * (p.1.val + 1) := by rw [mul_add_one]; omega
      _ ≤ n * g := by rw [mul_comm n]; exact Nat.mul_le_mul_left _ (ZMod.val_lt p.1)
  have h : g * p.1.val + p.2.val = g * p'.1.val + p'.2.val := by
    simpa only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _)] using h
  have hg : 0 < g := NeZero.pos g
  have h₁ := congrArg (· / g) h
  have h₂ := congrArg (· % g) h
  simp only [Nat.mul_add_div hg, Nat.div_eq_of_lt (Fin.is_lt _), add_zero] at h₁
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (Fin.is_lt _)] at h₂
  exact Prod.ext (ZMod.val_injective n h₁) (Fin.ext h₂)

/-- A sum over the points `j / n + o / (n * g)` of the circle is the sum over the multiples of
`1 / (n * g)`. -/
theorem sum_toAddCircle_add_fin {M : Type*} [AddCommMonoid M] [NeZero (n * g)]
    (f : UnitAddCircle → M) :
    ∑ p : ZMod n × Fin g, f (toAddCircle p.1 + ((p.2.val / (n * g) : ℝ) : UnitAddCircle)) =
      ∑ a : ZMod (n * g), f (toAddCircle a) := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  have : NeZero g := ⟨(mul_ne_zero_iff.1 (NeZero.ne (n * g))).2⟩
  have hg : (g : ℝ) ≠ 0 := NeZero.ne _
  refine Fintype.sum_bijective _ bijective_place _ _ fun p ↦ congrArg f ?_
  rw [toAddCircle_natCast, toAddCircle_apply, ← AddCircle.coe_add]
  congr 1
  push_cast
  field_simp

end ZMod
