/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # Real powers of positive contractions -/

@[expose] public section

/-- Positive real powers of a positive contraction in a C⋆-algebra are contractions. -/
theorem CFC.rpow_le_one_of_nonneg_of_le_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (h0 : 0 ≤ a) (h1 : a ≤ 1) {t : ℝ} (ht : 0 < t) : a ^ t ≤ 1 := by
  refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ CFC.rpow_nonneg).1 ?_
  rw [CFC.norm_rpow a ht h0]
  exact Real.rpow_le_one (norm_nonneg _) ((CStarAlgebra.norm_le_one_iff_of_nonneg a h0).2 h1) ht.le
