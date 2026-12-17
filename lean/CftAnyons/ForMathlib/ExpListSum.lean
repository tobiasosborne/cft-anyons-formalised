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
    rw [List.pairwise_cons] at h
    rw [List.sum_cons, List.map_cons, List.prod_cons, ← ih h.2]
    refine exp_add_of_commute ?_
    clear ih
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.sum_cons]
      exact (h.1 y (by simp)).add_right (ih ⟨fun z hz ↦ h.1 z (by simp [hz]), h.2.of_cons⟩)

end NormedSpace
