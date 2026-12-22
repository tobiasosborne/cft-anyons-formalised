/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic

/-! # Orthonormal copies of objects

A family of morphisms `A i ⟶ X` that are isometries with orthogonal ranges. -/

@[expose] public section

universe v u

namespace CategoryTheory

open scoped DaggerCategory

/-- Orthonormal copies of the objects `A i` in `X`: each `v i` is an isometry, and different ones
are orthogonal. `db: object-copies` -/
def IsObjectCopies {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C] {ι : Type*}
    {A : ι → C} {X : C} (v : ∀ i, A i ⟶ X) : Prop :=
  (∀ i, v i ≫ (v i)† = 𝟙 (A i)) ∧ ∀ i j, i ≠ j → v i ≫ (v j)† = 0

end CategoryTheory
