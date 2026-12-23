/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CategoryTheory.DaggerSemisimple
public import CftAnyons.Results.Carrier.InducedHalfBraiding
public import CftAnyons.Results.Fusion.CentreFusion.Sums
public import CftAnyons.Results.Fusion.DualHalfBraiding
public import CftAnyons.Results.Fusion.StandardDuals

/-!
# The unitary centre of a unitary fusion category is a unitary fusion category

Module `centre-semisimple`. The unitary centre is the full subcategory of the Drinfeld centre on the
objects with a unitary half-braiding. It is semisimple: every object is a finite direct sum of
simple objects. It has finitely many simple objects up to isomorphism, because every simple object
is a quotient of the induced object of a simple object of the category.

Nothing is said on half-braidings that are not unitary.

## Main results

* `CategoryTheory.Center.isUnitaryFusionCategory`: the unitary centre is a unitary fusion category.
* `CategoryTheory.Center.exists_simple_objects`: the finite list of its simple objects.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The hom spaces of the unitary centre are finite dimensional. -/
theorem finiteDimensional_hom (z w : (isUnitary C).FullSubcategory) :
    FiniteDimensional ℂ (z ⟶ w) := by
  sorry

/-- The unit object of the unitary centre is simple. -/
theorem simple_unit : Simple (𝟙_ (isUnitary C).FullSubcategory) := by
  sorry

/-- The unitary centre is semisimple. -/
theorem isSemisimpleCategory : IsSemisimpleCategory (isUnitary C).FullSubcategory := by
  sorry

/-- Finitely many simple objects of the unitary centre represent all of them. -/
theorem exists_simple_representatives :
    ∃ (n : ℕ) (S : Fin n → (isUnitary C).FullSubcategory), (∀ i, Simple (S i)) ∧
      ∀ X : (isUnitary C).FullSubcategory, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  sorry

/-- Every object of the unitary centre has a dual on both sides. -/
theorem nonempty_duals (z : (isUnitary C).FullSubcategory) :
    Nonempty (HasRightDual z) ∧ Nonempty (HasLeftDual z) := by
  sorry

/-- The adjoint of the unitary centre is positive. -/
theorem daggerPositive : DaggerPositive (isUnitary C).FullSubcategory := by
  sorry

/-- The unitary centre of a unitary fusion category is a unitary fusion category.
`module: centre-semisimple.fusion` -/
theorem isUnitaryFusionCategory (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    IsUnitaryFusionCategory (Center.isUnitary C).FullSubcategory :=
  { isSemisimpleCategory, daggerPositive with
    finiteDimensional_hom := finiteDimensional_hom
    exists_simple_representatives := exists_simple_representatives
    simple_tensorUnit := simple_unit
    nonempty_hasRightDual := fun z ↦ (nonempty_duals z).1
    nonempty_hasLeftDual := fun z ↦ (nonempty_duals z).2 }

/-- The unitary centre has finitely many pairwise non-isomorphic simple objects with standard duals,
every simple object is isomorphic to one of them, every object is an orthogonal sum of simple ones,
and the endomorphisms of a simple object are the complex numbers.
`module: centre-semisimple.simples` -/
theorem exists_simple_objects (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    (∃ (n : ℕ) (Z Z' : Fin n → (Center.isUnitary C).FullSubcategory)
        (p : ∀ i, ExactPairing (Z i) (Z' i)),
      (∀ i, Simple (Z i)) ∧ (∀ i, @ExactPairing.IsStandard _ _ _ _ (Z i) (Z' i) (p i)) ∧
      (∀ i j, Nonempty (Z i ≅ Z j) → i = j) ∧
      ∀ z : (Center.isUnitary C).FullSubcategory, Simple z → ∃ i, Nonempty (z ≅ Z i)) ∧
    (∀ z : (Center.isUnitary C).FullSubcategory,
      ∃ (n : ℕ) (Z : Fin n → (Center.isUnitary C).FullSubcategory) (u : ∀ i, Z i ⟶ z),
        (∀ i, Simple (Z i)) ∧ (∀ i, u i ≫ (u i)† = 𝟙 (Z i)) ∧
        (∀ i j, i ≠ j → u i ≫ (u j)† = 0) ∧ ∑ i, (u i)† ≫ u i = 𝟙 z) ∧
    ∀ z : (Center.isUnitary C).FullSubcategory, Simple z ↔
      𝟙 z ≠ 0 ∧ ∀ h : z ⟶ z, ∃ c : ℂ, h = c • 𝟙 z := by
  sorry

end CategoryTheory.Center
