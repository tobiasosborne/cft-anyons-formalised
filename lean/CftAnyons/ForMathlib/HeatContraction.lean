/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

import CftAnyons.ForMathlib.FunctionalCalculusIntertwining
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! # The heat of a nonnegative element of a C⋆-algebra is a contraction -/

@[expose] public section

namespace CStarAlgebra

open NormedSpace Set

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a : A} {t : ℝ}

/-- For `0 ≤ a` and `0 ≤ t` the heat `exp (-t a)` lies between `0` and `1`. -/
theorem exp_neg_smul_mem_Icc (ha : 0 ≤ a) (ht : 0 ≤ t) : exp (-t • a) ∈ Icc (0 : A) 1 := by
  rw [← CFC.cfc_exp_neg_smul a (.of_nonneg ha)]
  exact ⟨cfc_nonneg fun _ _ ↦ Real.exp_nonneg _,
    cfc_le_one _ a fun x hx ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (spectrum_nonneg_of_nonneg ha hx))⟩

/-- For `0 ≤ a` and `0 ≤ t` the heat `exp (-t a)` has norm at most one. -/
theorem norm_exp_neg_smul_le_one (ha : 0 ≤ a) (ht : 0 ≤ t) : ‖exp (-t • a)‖ ≤ 1 :=
  (norm_le_one_iff_of_nonneg _ (exp_neg_smul_mem_Icc ha ht).1).2 (exp_neg_smul_mem_Icc ha ht).2

end CStarAlgebra
