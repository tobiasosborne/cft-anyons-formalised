/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Embeddings that move an irrational element of a number field

## Main results

* `NumberField.exists_ringHom_apply_ne`: an element of a number field that is not rational is moved
  by some embedding.
-/

public section

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (A : Type*) [Field A] [CharZero A] [IsAlgClosed A]

/-- For an element `x` of a number field that is not rational and an embedding `ψ` into an
algebraically closed field, some other embedding takes a different value at `x`. -/
theorem exists_ringHom_apply_ne {x : K} (hx : x ∉ (algebraMap ℚ K).range) (ψ : K →+* A) :
    ∃ φ : K →+* A, φ x ≠ ψ x := by
  by_contra! h
  refine hx (minpoly.natDegree_eq_one_iff.1 ?_)
  have hint : IsIntegral ℚ x := .of_finite ℚ x
  rw [← Polynomial.card_rootSet_eq_natDegree (K := A) (minpoly.irreducible hint).separable
    (IsAlgClosed.splits _), Fintype.card_eq_one_iff_nonempty_unique]
  have hroot := Embeddings.range_eval_eq_rootSet_minpoly K A x
  have hsing : (minpoly ℚ x).rootSet A = {ψ x} := by
    rw [← hroot]
    exact Set.eq_singleton_iff_unique_mem.2 ⟨⟨ψ, rfl⟩, by rintro _ ⟨φ, rfl⟩; exact h φ⟩
  rw [hsing]
  exact ⟨inferInstance⟩

end NumberField
