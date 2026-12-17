/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The component of a half-braiding at the unit object

Naturality and multiplicativity determine the component of a half-braiding at the unit. It is the
composite of the unitors. So a morphism `u : 𝟙_ C ⟶ U ⊗ V` can be pulled through the strand of a
half-braiding.
-/

@[expose] public section

universe v u

namespace CategoryTheory.HalfBraiding

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The component of a half-braiding at the unit object is given by the unitors.
`module: bend-full-turn.braiding` -/
theorem β_tensorUnit_hom (e : HalfBraiding X) : (e.β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  have h := e.naturality (λ_ (𝟙_ C)).hom
  rw [HalfBraiding.monoidal] at h
  -- in unit coordinates the component is idempotent, and it is invertible
  have h₂ : X ◁ (λ_ (𝟙_ C)).hom ≫ (e.β (𝟙_ C)).hom =
      ((α_ _ _ _).inv ≫ ((e.β (𝟙_ C)).hom ≫ (λ_ X).hom) ▷ 𝟙_ C) ≫ (e.β (𝟙_ C)).hom := by
    rw [h]
    calc
      _ = 𝟙 _ ⊗≫ (e.β (𝟙_ C)).hom ▷ 𝟙_ C ⊗≫ (𝟙_ C ◁ (e.β (𝟙_ C)).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [id_whiskerLeft]; monoidal
  rw [cancel_mono, Iso.eq_inv_comp, triangle, whiskerRight_iff] at h₂
  rw [h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A morphism from the unit to `U ⊗ V` created to the right of `X` and moved past `X` by its first
leg is the same morphism created to the left of `X` and moved back by its second leg.
`module: bend-full-turn.braiding` -/
theorem whiskerLeft_comp_β_whiskerRight (e : HalfBraiding X) {U V : C} (u : 𝟙_ C ⟶ U ⊗ V) :
    X ◁ u ≫ (α_ _ _ _).inv ≫ (e.β U).hom ▷ V =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ u ▷ X ≫ (α_ _ _ _).hom ≫ U ◁ (e.β V).inv ≫ (α_ _ _ _).inv := by
  have h := e.naturality u =≫ ((α_ _ _ _).hom ≫ U ◁ (e.β V).inv ≫ (α_ _ _ _).inv)
  rw [HalfBraiding.monoidal, β_tensorUnit_hom] at h
  simp only [Category.assoc] at h
  rw [← h]
  simp

end CategoryTheory.HalfBraiding
