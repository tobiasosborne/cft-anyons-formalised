/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Half-braidings from natural and multiplicative families of split epimorphisms

A half-braiding on `Y` is a natural and multiplicative family of isomorphisms `Y ⊗ W ≅ W ⊗ Y`. If
every `W` has a left dual, it is enough that every member of the family has a section. The component
at the unit is idempotent in unit coordinates, so a section makes it the composite of the unitors.
Then the component at a left dual of `W` gives a retraction of the component at `W`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.HalfBraiding

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Y : C}

/-- A natural and multiplicative family `Y ⊗ W ⟶ W ⊗ Y` whose component at the unit has a section
is given at the unit by the unitors. -/
theorem eq_unitors_of_comp_eq_id (e : ∀ W : C, Y ⊗ W ⟶ W ⊗ Y)
    (natural : ∀ {U V : C} (f : U ⟶ V), Y ◁ f ≫ e V = e U ≫ f ▷ Y)
    (monoidal : ∀ U V : C, e (U ⊗ V) = (α_ Y U V).inv ≫ e U ▷ V ≫ (α_ U Y V).hom ≫
      U ◁ e V ≫ (α_ U V Y).inv)
    {s : 𝟙_ C ⊗ Y ⟶ Y ⊗ 𝟙_ C} (hs : s ≫ e (𝟙_ C) = 𝟙 _) :
    e (𝟙_ C) = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  set f := e (𝟙_ C) with hf
  have h := natural (λ_ (𝟙_ C)).hom
  rw [monoidal, ← hf] at h
  -- in unit coordinates the component is idempotent
  have hff : f = f ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫ f := by
    calc
      f = 𝟙 _ ⊗≫ (Y ◁ (λ_ (𝟙_ C)).hom ≫ f) := by monoidal
      _ = _ := by rw [h]; monoidal
  have hs' : (λ_ Y).hom ≫ (ρ_ Y).inv ≫ f = 𝟙 _ := by
    simpa only [reassoc_of% hs, hs] using (congrArg (s ≫ ·) hff).symm
  rw [← Category.comp_id ((ρ_ Y).hom ≫ (λ_ Y).inv), ← hs']
  simp

/-- A natural and multiplicative family `Y ⊗ W ⟶ W ⊗ Y` whose members all have a section is a
half-braiding if every object has a left dual. -/
theorem exists_of_comp_eq_id [∀ W : C, Nonempty (HasLeftDual W)] (e : ∀ W : C, Y ⊗ W ⟶ W ⊗ Y)
    (natural : ∀ {U V : C} (f : U ⟶ V), Y ◁ f ≫ e V = e U ≫ f ▷ Y)
    (monoidal : ∀ U V : C, e (U ⊗ V) = (α_ Y U V).inv ≫ e U ▷ V ≫ (α_ U Y V).hom ≫
      U ◁ e V ≫ (α_ U V Y).inv)
    (s : ∀ W : C, W ⊗ Y ⟶ Y ⊗ W) (hs : ∀ W, s W ≫ e W = 𝟙 _) :
    ∃ b : HalfBraiding Y, (∀ W, (b.β W).hom = e W) ∧ ∀ W, (b.β W).inv = s W := by
  have unit := eq_unitors_of_comp_eq_id e natural monoidal (hs _)
  have retraction (W : C) : ∃ r, e W ≫ r = 𝟙 _ := by
    obtain ⟨⟨L, p⟩⟩ := ‹∀ W : C, Nonempty (HasLeftDual W)› W
    refine ⟨𝟙 _ ⊗≫ (W ⊗ Y) ◁ η_ L W ⊗≫ W ◁ e L ▷ W ⊗≫ ε_ L W ▷ (Y ⊗ W) ⊗≫ 𝟙 _, ?_⟩
    have h := natural (ε_ L W)
    rw [monoidal, unit] at h
    calc
      _ = 𝟙 _ ⊗≫ (e W ▷ 𝟙_ C ≫ (W ⊗ Y) ◁ η_ L W) ⊗≫ W ◁ e L ▷ W ⊗≫
            ε_ L W ▷ (Y ⊗ W) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Y ⊗ W) ◁ η_ L W ⊗≫ (((α_ Y W L).inv ≫ e W ▷ L ≫ (α_ W Y L).hom ≫
            W ◁ e L ≫ (α_ W L Y).inv) ≫ ε_ L W ▷ Y) ▷ W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (W ◁ η_ L W ⊗≫ ε_ L W ▷ W) ⊗≫ 𝟙 _ := by rw [← h]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  have hs' (W : C) : e W ≫ s W = 𝟙 _ := by
    obtain ⟨r, hr⟩ := retraction W
    have : s W = r := by
      rw [← Category.comp_id (s W), ← hr, reassoc_of% hs W]
    rw [this, hr]
  exact ⟨{ β := fun W ↦ ⟨e W, s W, hs' W, hs W⟩
           monoidal := monoidal
           naturality := natural }, fun _ ↦ rfl, fun _ ↦ rfl⟩

end CategoryTheory.HalfBraiding
