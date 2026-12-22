/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Operators commuting with every operator are scalar -/

@[expose] public section

open scoped InnerProductSpace

/-- An operator that commutes with every bounded operator is the multiple of the identity given by
its expectation in any unit vector. -/
theorem ContinuousLinearMap.eq_inner_smul_one_of_forall_commute {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a : E →L[ℂ] E} (ha : ∀ b, Commute b a) {e : E}
    (he : ‖e‖ = 1) : a = ⟪e, a e⟫_ℂ • 1 := by
  ext1 x
  have h := DFunLike.congr_fun (ha ((innerSL ℂ e).smulRight x)).eq e
  simpa [inner_self_eq_norm_sq_to_K, he] using h.symm
