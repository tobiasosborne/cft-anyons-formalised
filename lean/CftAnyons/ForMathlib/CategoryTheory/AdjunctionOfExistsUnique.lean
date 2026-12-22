/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# Left adjoints from free objects

A functor has a left adjoint if every object of its target has a free object, given by an existence
and uniqueness statement for morphisms.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor `G` is a right adjoint if every object `X` has a morphism `η : X ⟶ G.obj Y` through
which every morphism `X ⟶ G.obj Z` factors uniquely. -/
theorem isRightAdjoint_of_existsUnique (G : D ⥤ C)
    (h : ∀ X : C, ∃ (Y : D) (η : X ⟶ G.obj Y), ∀ (Z : D) (f : X ⟶ G.obj Z),
      ∃! g : Y ⟶ Z, η ≫ G.map g = f) : G.IsRightAdjoint := by
  rw [isRightAdjoint_iff_hasInitial_structuredArrow]
  intro X
  obtain ⟨Y, η, h⟩ := h X
  choose g hg huniq using h
  exact (Limits.IsInitial.ofUniqueHom (X := StructuredArrow.mk η)
    (fun A ↦ StructuredArrow.homMk (g A.right A.hom) (hg _ _))
    fun A m ↦ StructuredArrow.ext _ _ (huniq _ _ _ (StructuredArrow.w m))).hasInitial

end CategoryTheory.Functor
