/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Basic
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Dagger monoidal categories

The adjoint is compatible with a monoidal structure if `(f ⊗ₘ g)† = f† ⊗ₘ g†` and the associators
and unitors are unitary. Both structures are data that already exist, so this is a property. It is
stated with whiskerings, as in `CategoryTheory.MonoidalPreadditive`.

## Main definitions

* `CategoryTheory.DaggerMonoidal`: the compatibility.
* `CategoryTheory.DaggerCategory.dagger_tensorHom`: the adjoint of a tensor product of morphisms.
* `CategoryTheory.Iso.IsUnitary.tensorIso` and its companions: closure of unitaries under tensoring.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

/-- A dagger monoidal category: the adjoint preserves tensor products of morphisms, and the
associators and unitors are unitary. `db: dagger-monoidal` -/
class DaggerMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C] [DaggerCategory C] :
    Prop where
  dagger_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) : (X ◁ f)† = X ◁ f†
  dagger_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) : (f ▷ Z)† = f† ▷ Z
  associator_isUnitary (X Y Z : C) : (α_ X Y Z).IsUnitary
  leftUnitor_isUnitary (X : C) : (λ_ X).IsUnitary
  rightUnitor_isUnitary (X : C) : (ρ_ X).IsUnitary

attribute [simp] DaggerMonoidal.dagger_whiskerLeft DaggerMonoidal.dagger_whiskerRight

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C] [DaggerMonoidal C]

namespace DaggerCategory

@[simp]
theorem dagger_associator_hom (X Y Z : C) : (α_ X Y Z).hom† = (α_ X Y Z).inv :=
  DaggerMonoidal.associator_isUnitary X Y Z

@[simp]
theorem dagger_associator_inv (X Y Z : C) : (α_ X Y Z).inv† = (α_ X Y Z).hom :=
  (DaggerMonoidal.associator_isUnitary X Y Z).dagger_inv

@[simp]
theorem dagger_leftUnitor_hom (X : C) : (λ_ X).hom† = (λ_ X).inv :=
  DaggerMonoidal.leftUnitor_isUnitary X

@[simp]
theorem dagger_leftUnitor_inv (X : C) : (λ_ X).inv† = (λ_ X).hom :=
  (DaggerMonoidal.leftUnitor_isUnitary X).dagger_inv

@[simp]
theorem dagger_rightUnitor_hom (X : C) : (ρ_ X).hom† = (ρ_ X).inv :=
  DaggerMonoidal.rightUnitor_isUnitary X

@[simp]
theorem dagger_rightUnitor_inv (X : C) : (ρ_ X).inv† = (ρ_ X).hom :=
  (DaggerMonoidal.rightUnitor_isUnitary X).dagger_inv

@[simp]
theorem dagger_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g)† = f† ⊗ₘ g† := by
  rw [tensorHom_def, dagger_comp, DaggerMonoidal.dagger_whiskerLeft,
    DaggerMonoidal.dagger_whiskerRight, tensorHom_def']

end DaggerCategory

namespace Iso.IsUnitary

theorem whiskerLeft (X : C) {Y Z : C} {i : Y ≅ Z} (h : i.IsUnitary) :
    (whiskerLeftIso X i).IsUnitary := by
  simp [IsUnitary, h.dagger_hom]

theorem whiskerRight {Y Z : C} {i : Y ≅ Z} (h : i.IsUnitary) (X : C) :
    (whiskerRightIso i X).IsUnitary := by
  simp [IsUnitary, h.dagger_hom]

theorem tensorIso {X₁ Y₁ X₂ Y₂ : C} {i : X₁ ≅ Y₁} {j : X₂ ≅ Y₂} (hi : i.IsUnitary)
    (hj : j.IsUnitary) : (i ⊗ᵢ j).IsUnitary := by
  simp [IsUnitary, hi.dagger_hom, hj.dagger_hom]

end Iso.IsUnitary

end CategoryTheory
