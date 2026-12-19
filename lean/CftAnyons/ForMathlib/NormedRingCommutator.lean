/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Normed.Ring.Basic

/-! # Norm estimate for a ring commutator -/

@[expose] public section

/-- The ring commutator has norm at most twice the product of the norms. -/
theorem Ring.norm_lie_le {A : Type*} [NormedRing A] (X Y : A) : ‖⁅X, Y⁆‖ ≤ 2 * ‖X‖ * ‖Y‖ :=
  calc
    _ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring
