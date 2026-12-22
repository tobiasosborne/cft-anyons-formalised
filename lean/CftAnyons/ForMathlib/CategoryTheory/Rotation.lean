/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Rotation of a morphism between tensor products

Let `A` and `B` have right duals `A'` and `B'`. A morphism `y : W ⊗ B ⟶ A` has a rotation
`A' ⊗ W ⟶ B'`: create `B` and its dual on the right, apply `y`, annihilate `A` and its dual on the
left. For `W = 𝟙_ C` this is the transpose of a morphism, up to unitors. The rotation is linear,
natural in `W`, and it reverses the composition of a morphism `V ⊗ D ⟶ B` with one
`U ⊗ B ⟶ A`.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.ExactPairing

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Morphisms into a right dual are determined by their pairing with the object. -/
private theorem hom_ext_of_whiskerRight_evaluation {Z X X' : C} [ExactPairing X X'] {f g : Z ⟶ X'}
    (h : f ▷ X ≫ ε_ X X' = g ▷ X ≫ ε_ X X') : f = g := by
  have key (k : Z ⟶ X') : k = 𝟙 _ ⊗≫ Z ◁ η_ X X' ⊗≫ (k ▷ X ≫ ε_ X X') ▷ X' ⊗≫ 𝟙 _ := by
    symm
    calc
      _ = 𝟙 _ ⊗≫ (Z ◁ η_ X X' ≫ k ▷ (X ⊗ X')) ⊗≫ ε_ X X' ▷ X' ⊗≫ 𝟙 _ := by monoidal
      _ = k ⊗≫ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  rw [key f, key g, h]

variable {A B D U V W : C} (A' B' D' : C) [ExactPairing A A'] [ExactPairing B B']
  [ExactPairing D D']

/-- The rotation `A' ⊗ W ⟶ B'` of a morphism `W ⊗ B ⟶ A`, for right duals `A'` of `A` and `B'` of
`B`. -/
def rotate (y : W ⊗ B ⟶ A) : A' ⊗ W ⟶ B' :=
  𝟙 _ ⊗≫ (A' ⊗ W) ◁ η_ B B' ⊗≫ A' ◁ y ▷ B' ⊗≫ ε_ A A' ▷ B' ⊗≫ 𝟙 _

/-- The rotation is the morphism that pairs with `B` as the given morphism pairs with `A'`. -/
@[reassoc]
theorem rotate_comp_evaluation (y : W ⊗ B ⟶ A) :
    rotate A' B' y ▷ B ≫ ε_ B B' = (α_ _ _ _).hom ≫ A' ◁ y ≫ ε_ A A' := by
  calc
    _ = 𝟙 _ ⊗≫ (A' ⊗ W) ◁ η_ B B' ▷ B ⊗≫ ((A' ◁ y ≫ ε_ A A') ▷ (B' ⊗ B) ≫
          𝟙_ C ◁ ε_ B B') ⊗≫ 𝟙 _ := by dsimp only [rotate]; monoidal
    _ = 𝟙 _ ⊗≫ (A' ⊗ W) ◁ (η_ B B' ▷ B ⊗≫ B ◁ ε_ B B') ⊗≫ A' ◁ y ≫ ε_ A A' := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- Creating `A` and its dual before the rotation moves the morphism to the other side. -/
@[reassoc]
theorem coevaluation_comp_rotate (y : W ⊗ B ⟶ A) :
    η_ A A' ▷ W ⊗≫ A ◁ rotate A' B' y = 𝟙 _ ⊗≫ W ◁ η_ B B' ⊗≫ y ▷ B' := by
  calc
    _ = 𝟙 _ ⊗≫ (η_ A A' ▷ (W ⊗ 𝟙_ C) ≫ (A ⊗ A') ◁ (W ◁ η_ B B' ⊗≫ y ▷ B')) ⊗≫
          A ◁ ε_ A A' ▷ B' ⊗≫ 𝟙 _ := by dsimp only [rotate]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ η_ B B' ⊗≫ y ▷ B' ⊗≫ (η_ A A' ▷ A ⊗≫ A ◁ ε_ A A') ▷ B' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- The rotation is natural in the spectator. -/
theorem rotate_whiskerRight_comp (f : W ⟶ V) (y : V ⊗ B ⟶ A) :
    rotate A' B' (f ▷ B ≫ y) = A' ◁ f ≫ rotate A' B' y := by
  apply hom_ext_of_whiskerRight_evaluation (X := B)
  rw [rotate_comp_evaluation, comp_whiskerRight, Category.assoc, rotate_comp_evaluation]
  simp

/-- The rotation reverses the composition of morphisms `V ⊗ D ⟶ B` and `U ⊗ B ⟶ A`. -/
theorem rotate_whiskerLeft_comp (y : U ⊗ B ⟶ A) (w : V ⊗ D ⟶ B) :
    rotate A' D' ((α_ _ _ _).hom ≫ U ◁ w ≫ y) =
      (α_ _ _ _).inv ≫ rotate A' B' y ▷ V ≫ rotate B' D' w := by
  apply hom_ext_of_whiskerRight_evaluation (X := D)
  simp only [comp_whiskerRight, Category.assoc, rotate_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (A' ⊗ U) ◁ w ⊗≫ ((α_ _ _ _).hom ≫ A' ◁ y ≫ ε_ A A') := by monoidal
    _ = 𝟙 _ ⊗≫ ((A' ⊗ U) ◁ w ≫ rotate A' B' y ▷ B) ⊗≫ ε_ B B' := by
      rw [← rotate_comp_evaluation A' B' y]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The rotation is additive. -/
theorem rotate_add (y z : W ⊗ B ⟶ A) :
    rotate A' B' (y + z) = rotate A' B' y + rotate A' B' z := by
  simp [rotate, monoidalComp, MonoidalPreadditive.whiskerLeft_add,
    MonoidalPreadditive.add_whiskerRight]

/-- The rotation commutes with scalars. -/
theorem rotate_smul {R : Type w} [Semiring R] [Linear R C] [MonoidalLinear R C] (r : R)
    (y : W ⊗ B ⟶ A) : rotate A' B' (r • y) = r • rotate A' B' y := by
  simp [rotate, monoidalComp]

end Linear

end CategoryTheory.ExactPairing
