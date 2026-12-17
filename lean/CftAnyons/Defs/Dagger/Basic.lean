/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.CategoryTheory.Iso

/-!
# Dagger categories

A dagger category is a category with an involutive contravariant operation `f ↦ f†` on morphisms
that fixes objects. This is the only class of the project that carries the adjoint as data.
Compatibility with a linear or a monoidal structure and positivity are `Prop` mixins over it, in the
other files of `CftAnyons/Defs/Dagger/`.

## Main definitions

* `CategoryTheory.DaggerCategory`: the adjoint of morphisms, with notation `f†` in the scope
  `CategoryTheory.DaggerCategory`.
* `CategoryTheory.Iso.IsUnitary`: an isomorphism whose inverse is its adjoint.
-/

@[expose] public section

universe v u

namespace CategoryTheory

/-- A dagger category: every morphism `f : X ⟶ Y` has an adjoint `f† : Y ⟶ X`, the operation is
involutive and reverses composition. `db: dagger-category` -/
class DaggerCategory (C : Type u) [Category.{v} C] where
  /-- The adjoint of a morphism. -/
  dagger {X Y : C} (f : X ⟶ Y) : Y ⟶ X
  dagger_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : dagger (f ≫ g) = dagger g ≫ dagger f
  dagger_dagger {X Y : C} (f : X ⟶ Y) : dagger (dagger f) = f

namespace DaggerCategory

@[inherit_doc] scoped postfix:1024 "†" => DaggerCategory.dagger

end DaggerCategory

open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

attribute [simp] DaggerCategory.dagger_dagger
attribute [simp, reassoc] DaggerCategory.dagger_comp

namespace DaggerCategory

variable {X Y Z : C}

@[simp]
theorem dagger_id (X : C) : (𝟙 X)† = 𝟙 X := by
  have h := dagger_comp ((𝟙 X)†) (𝟙 X)
  rw [Category.comp_id, dagger_dagger] at h
  simpa using h.symm

theorem dagger_injective : Function.Injective (dagger : (X ⟶ Y) → (Y ⟶ X)) := fun f g h ↦ by
  rw [← dagger_dagger f, h, dagger_dagger]

@[simp]
theorem dagger_inj {f g : X ⟶ Y} : f† = g† ↔ f = g := dagger_injective.eq_iff

theorem dagger_eq_iff {f : X ⟶ Y} {g : Y ⟶ X} : f† = g ↔ f = g† := by
  rw [← dagger_inj, dagger_dagger]

end DaggerCategory

namespace Iso

variable {X Y Z : C}

/-- An isomorphism is unitary if its inverse is its adjoint. `db: unitary-isomorphism` -/
def IsUnitary (i : X ≅ Y) : Prop := i.hom† = i.inv

namespace IsUnitary

theorem dagger_hom {i : X ≅ Y} (h : i.IsUnitary) : i.hom† = i.inv := h

theorem dagger_inv {i : X ≅ Y} (h : i.IsUnitary) : i.inv† = i.hom := by
  rw [← h.dagger_hom, DaggerCategory.dagger_dagger]

theorem refl (X : C) : (Iso.refl X).IsUnitary := DaggerCategory.dagger_id X

theorem symm {i : X ≅ Y} (h : i.IsUnitary) : i.symm.IsUnitary := h.dagger_inv

theorem trans {i : X ≅ Y} {j : Y ≅ Z} (hi : i.IsUnitary) (hj : j.IsUnitary) :
    (i ≪≫ j).IsUnitary := by
  simp [IsUnitary, hi.dagger_hom, hj.dagger_hom]

end IsUnitary

end Iso

end CategoryTheory
