/-
Copyright (c) 2026 Tobias J. Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias J. Osborne
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Dimension of the span of a selection of vectors -/

@[expose] public section

open Module Submodule

/-- The span of a finite linearly independent selection of vectors has the dimension of the
selection. Auxiliary to `module: anchored-completion.ordered`. -/
theorem LinearIndepOn.finrank_span_image {R M ι : Type*} [Ring R] [StrongRankCondition R]
    [AddCommGroup M] [Module R M] {v : ι → M} {s : Finset ι} (hv : LinearIndepOn R v s) :
    finrank R (span R (v '' s)) = s.card := by
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card hv).trans (Fintype.card_coe s)
