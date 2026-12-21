/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Results.Limits.ExtendedTraceNorm

/-! # The finite-spin heat interface on the trivial Hilbert space -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

/-- The trivial dynamics on `ℂ` has vacuum, rotations, and heat equal to one. -/
example : NetDynamics (1 : ℂ) (fun _ ↦ 1) (1 : ℂ →L[ℂ] ℂ) where
  norm_vacuum := by simp
  nonneg := zero_le_one
  le_one := le_rfl
  injective := fun _ _ h ↦ by simpa using h
  apply_vacuum := by simp
  eq_smul_vacuum_of_apply_eq := fun ξ _ ↦ ⟨ξ, by simp⟩
  extendedTraceNorm_rpow_ne_top := fun _ _ ↦ by
    rw [CFC.one_rpow]
    exact ne_top_of_le_ne_top (by simp) (extendedTraceNorm_le_finrank_mul _)
  rotation_comp := fun _ ↦ by simp

end CftAnyons
