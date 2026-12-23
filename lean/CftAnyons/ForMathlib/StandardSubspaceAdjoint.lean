/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-! # Adjoints and symplectic complements -/

public section

namespace ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If a bounded operator maps `S` into `T`, then its adjoint maps the symplectic complement of `T`
into that of `S`. -/
theorem star_apply_mem_symplComp {S T : ClosedSubmodule ℝ H} {A : H →L[ℂ] H}
    (hA : ∀ x ∈ S, A x ∈ T) {y : H} (hy : y ∈ T.symplComp) : star A y ∈ S.symplComp := by
  rw [mem_symplComp_iff] at hy ⊢
  intro x hx
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact hy _ (hA x hx)

end ClosedSubmodule
