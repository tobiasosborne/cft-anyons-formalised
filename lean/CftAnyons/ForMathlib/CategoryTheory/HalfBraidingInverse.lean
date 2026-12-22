/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CategoryTheory.HalfBraidingUnit

/-!
# The inverse of a half-braiding

Naturality and multiplicativity of a half-braiding, and its component at the unit, solved for the
inverse isomorphisms `U ⊗ X ⟶ X ⊗ U`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.HalfBraiding

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The inverse of a half-braiding is natural. -/
theorem β_inv_naturality (e : HalfBraiding X) {U V : C} (f : U ⟶ V) :
    f ▷ X ≫ (e.β V).inv = (e.β U).inv ≫ X ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, e.naturality, Iso.inv_hom_id_assoc]

/-- The inverse of a half-braiding is multiplicative. -/
theorem β_inv_tensor (e : HalfBraiding X) (U V : C) :
    (e.β (U ⊗ V)).inv = (α_ _ _ _).hom ≫ U ◁ (e.β V).inv ≫ (α_ _ _ _).inv ≫ (e.β U).inv ▷ V ≫
      (α_ _ _ _).hom := by
  rw [← cancel_mono (e.β (U ⊗ V)).hom, Iso.inv_hom_id, e.monoidal]
  simp [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]

/-- The inverse of the component at the unit object is given by the unitors. -/
theorem β_tensorUnit_inv (e : HalfBraiding X) :
    (e.β (𝟙_ C)).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [← cancel_epi (e.β (𝟙_ C)).hom, Iso.hom_inv_id, e.β_tensorUnit_hom]
  simp

end CategoryTheory.HalfBraiding
