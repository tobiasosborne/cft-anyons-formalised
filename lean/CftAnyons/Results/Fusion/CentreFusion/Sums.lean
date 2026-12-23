/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CategoryTheory.HalfBraidingOfSplit
public import CftAnyons.Results.Fusion.OrthogonalDecomposition
public import CftAnyons.Defs.UnitaryCentre

/-!
# Projections split and sums exist in the unitary centre

Module `centre-semisimple`. A projection of the unitary centre splits in the category, and the
half-braiding restricts to the summand. The orthogonal sum of objects with unitary half-braidings
has the sum of the half-braidings.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- A projection of the unitary centre is the range projection of an isometry of the centre. -/
theorem exists_isometry_of_projection {z : (isUnitary C).FullSubcategory} (p : z ⟶ z)
    (hp : p ≫ p = p) (hp' : p† = p) :
    ∃ (w : (isUnitary C).FullSubcategory) (v : w ⟶ z), v ≫ v† = 𝟙 w ∧ v† ≫ v = p := by
  sorry

/-- Finitely many objects of the unitary centre have an orthogonal sum. -/
theorem exists_orthogonal_sum (n : ℕ) (A : Fin n → (isUnitary C).FullSubcategory) :
    ∃ (B : (isUnitary C).FullSubcategory) (v : ∀ i, A i ⟶ B), (∀ i, v i ≫ (v i)† = 𝟙 (A i)) ∧
      (∀ i j, i ≠ j → v i ≫ (v j)† = 0) ∧ ∑ i, (v i)† ≫ v i = 𝟙 B := by
  sorry

end CategoryTheory.Center
