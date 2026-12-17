/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Exponentials of sums of commuting lists -/

@[expose] public section

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- The exponential of the sum of a list of pairwise commuting elements is the product of their
exponentials in the order of the list. `module: layered-heat.factorisation` -/
theorem exp_list_sum_of_pairwise_commute {l : List A} (h : l.Pairwise Commute) :
    exp l.sum = (l.map exp).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 h
    rw [List.sum_cons, List.map_cons, List.prod_cons, ← ih hl]
    exact exp_add_of_commute (Commute.list_sum_right x l hx)

end NormedSpace
