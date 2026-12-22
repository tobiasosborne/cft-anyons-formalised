/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CategoryTheory.HalfBraidingUnit
public import CftAnyons.Results.Carrier.InducedHalfBraiding.Braiding
public import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# The forgetful functor from the centre has a left adjoint with unitary values

Module `induced-half-braiding`. For an object `X` of a unitary fusion category the orthogonal
direct sum of the objects `S i ⊗ (X ⊗ S' i)` over the simple objects `S i` has a unitary
half-braiding. It is the value at `X` of a left adjoint of the forgetful functor from the Drinfeld
centre. The unit `η` of the adjunction is the inclusion of the summand of the unit object, scaled to
an isometry. A morphism `f : X ⟶ z` extends by moving `z` past `S i` and closing `S i` with its
dual.

## Main results

* `CategoryTheory.exists_standard_representatives`, in the part `Frames`.
* `CategoryTheory.Center.exists_induced`: the object, its decomposition, the unit and the universal
  property.
* `CategoryTheory.Center.isRightAdjoint_forget`: the forgetful functor from the Drinfeld centre has
  a left adjoint.
* `CategoryTheory.Center.isRightAdjoint_ι_comp_forget`: so has the one from the unitary centre.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' B B' V W X Z : C}

private theorem inv_natural (b : HalfBraiding Z) (f : V ⟶ W) :
    f ▷ Z ≫ (b.β W).inv = (b.β V).inv ≫ Z ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, b.naturality, Iso.inv_hom_id_assoc]

private theorem inv_tensor (b : HalfBraiding Z) (U V : C) :
    (b.β (U ⊗ V)).inv = (α_ _ _ _).hom ≫ U ◁ (b.β V).inv ≫ (α_ _ _ _).inv ≫ (b.β U).inv ▷ V ≫
      (α_ _ _ _).hom := by
  rw [← cancel_mono (b.β (U ⊗ V)).hom, Iso.inv_hom_id, b.monoidal]
  simp [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]

private theorem inv_unit (b : HalfBraiding Z) :
    (b.β (𝟙_ C)).inv = (λ_ Z).hom ≫ (ρ_ Z).inv := by
  rw [← cancel_epi (b.β (𝟙_ C)).hom, Iso.hom_inv_id, b.β_tensorUnit_hom]
  simp

variable [DaggerCategory C] [ExactPairing A A'] [ExactPairing B B']

/-- Creation of the pair `A'`, `A` to the right of `A ⊗ X`. -/
private def cup (A A' X : C) [ExactPairing A A'] : A ⊗ X ⟶ (A ⊗ (X ⊗ A')) ⊗ A :=
  𝟙 _ ⊗≫ (A ⊗ X) ◁ (ε_ A A')† ⊗≫ 𝟙 _

/-- The extension of `f : X ⟶ Z` to `A ⊗ (X ⊗ A')`: move `Z` past `A`, then close `A` with its
dual. -/
private def extend (A A' : C) [ExactPairing A A'] (b : HalfBraiding Z) (f : X ⟶ Z) :
    A ⊗ (X ⊗ A') ⟶ Z :=
  𝟙 _ ⊗≫ (A ◁ f ≫ (b.β A).inv) ▷ A' ⊗≫ Z ◁ (η_ A A')† ⊗≫ 𝟙 _

/-- The inclusion of `X` into `A ⊗ (X ⊗ A')` given by morphisms from the unit. -/
private def unitInclusion (X : C) (a : 𝟙_ C ⟶ A) (a' : 𝟙_ C ⟶ A') : X ⟶ A ⊗ (X ⊗ A') :=
  𝟙 _ ⊗≫ a ▷ X ⊗≫ (A ⊗ X) ◁ a' ⊗≫ 𝟙 _

variable [DaggerMonoidal C]

omit [ExactPairing B B'] [DaggerMonoidal C] in
private theorem cup_comp_block (x : A ⟶ W ⊗ B) (v : A' ⊗ A ⟶ B') :
    cup A A' X ≫ (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).hom ≫ (x ⊗ₘ X ◁ v) ≫ (α_ _ _ _).hom =
      𝟙 _ ⊗≫ x ▷ X ⊗≫ ((W ⊗ B) ⊗ X) ◁ ((ε_ A A')† ≫ v) ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ ((A ⊗ X) ◁ (ε_ A A')† ≫ (x ▷ X) ▷ (A' ⊗ A)) ⊗≫ ((W ⊗ B) ⊗ X) ◁ v ⊗≫ 𝟙 _ := by
      rw [cup, tensorHom_def]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A morphism out of `A ⊗ (X ⊗ A')` is determined by its composite with the cup. -/
private theorem eq_close_cup (h : A ⊗ (X ⊗ A') ⟶ Z) :
    h = 𝟙 _ ⊗≫ (cup A A' X ≫ h ▷ A) ▷ A' ⊗≫ Z ◁ (η_ A A')† ⊗≫ 𝟙 _ := by
  have triangle : (ε_ A A')† ▷ A' ⊗≫ A' ◁ (η_ A A')† = 𝟙 _ ⊗≫ 𝟙 A' ⊗≫ 𝟙 _ := by
    have := congrArg DaggerCategory.dagger (coevaluation_evaluation A A')
    simpa [-coevaluation_evaluation, monoidalComp] using this
  symm
  calc
    _ = 𝟙 _ ⊗≫ (A ⊗ X) ◁ (ε_ A A')† ▷ A' ⊗≫ (h ▷ (A ⊗ A') ≫ Z ◁ (η_ A A')†) ⊗≫ 𝟙 _ := by
      rw [cup]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ X) ◁ ((ε_ A A')† ▷ A' ⊗≫ A' ◁ (η_ A A')†) ⊗≫ h ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [triangle]; monoidal

omit [DaggerMonoidal C] in
/-- The extension of `f` by the tensor product `W ⊗ B` is the extension by `B`, then by `W`. -/
private theorem close_tensor (b : HalfBraiding Z) (f : X ⟶ Z) :
    𝟙 (W ⊗ (B ⊗ (X ⊗ B'))) ⊗≫ ((W ⊗ B) ◁ f ≫ (b.β (W ⊗ B)).inv) ▷ B' ⊗≫
        (Z ⊗ W) ◁ (η_ B B')† ⊗≫ 𝟙 _ =
      W ◁ extend B B' b f ≫ (b.β W).inv := by
  calc
    _ = 𝟙 _ ⊗≫ W ◁ (B ◁ f ≫ (b.β B).inv) ▷ B' ⊗≫ ((b.β W).inv ▷ (B ⊗ B') ≫
          (Z ⊗ W) ◁ (η_ B B')†) ⊗≫ 𝟙 _ := by
      rw [inv_tensor]; monoidal
    _ = _ := by rw [← whisker_exchange, extend]; monoidal

/-- The composite of the adjoint of a diagonal block with the extension of `f`. -/
private theorem dagger_block_comp_extend (b : HalfBraiding Z) (f : X ⟶ Z) (x : A ⟶ W ⊗ B) :
    ((α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).hom ≫ (x ⊗ₘ X ◁ rotate A' B' x†) ≫ (α_ _ _ _).hom)† ≫
        extend A A' b f ▷ W =
      (α_ _ _ _).inv ≫ (x† ≫ x) ▷ _ ≫ (α_ _ _ _).hom ≫ W ◁ extend B B' b f ≫ (b.β W).inv := by
  have h : A ◁ (rotate A' B' x†)† ⊗≫ (η_ A A')† ▷ W =
      x ▷ B' ⊗≫ W ◁ (η_ B B')† ⊗≫ 𝟙 _ := by
    have := congrArg DaggerCategory.dagger (coevaluation_comp_rotate A' B' x†)
    simpa [monoidalComp] using this
  calc
    _ = 𝟙 _ ⊗≫ x† ▷ (X ⊗ B') ⊗≫ (A ⊗ X) ◁ (rotate A' B' x†)† ⊗≫
          (A ◁ f ≫ (b.β A).inv) ▷ (A' ⊗ W) ⊗≫ Z ◁ (η_ A A')† ▷ W ⊗≫ 𝟙 _ := by
      simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_tensorHom,
        DaggerMonoidal.dagger_whiskerLeft, DaggerCategory.dagger_associator_hom]
      simp only [extend, tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ x† ▷ (X ⊗ B') ⊗≫ ((A ⊗ X) ◁ (rotate A' B' x†)† ≫
          (A ◁ f ≫ (b.β A).inv) ▷ (A' ⊗ W)) ⊗≫ Z ◁ (η_ A A')† ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (x† ▷ X ≫ A ◁ f ≫ (b.β A).inv) ▷ B' ⊗≫
          Z ◁ (A ◁ (rotate A' B' x†)† ⊗≫ (η_ A A')† ▷ W) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (x† ▷ X ≫ A ◁ f ≫ (b.β A).inv ≫ Z ◁ x) ▷ B' ⊗≫
          (Z ⊗ W) ◁ (η_ B B')† ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (x† ≫ x) ▷ (X ⊗ B') ⊗≫ ((W ⊗ B) ◁ f ≫ (b.β (W ⊗ B)).inv) ▷ B' ⊗≫
          (Z ⊗ W) ◁ (η_ B B')† ⊗≫ 𝟙 _ := by
      rw [← inv_natural, whisker_exchange_assoc]; monoidal
    _ = _ := by rw [← close_tensor]; monoidal

omit [DaggerMonoidal C] in
private theorem unitInclusion_comp_extend (b : HalfBraiding Z) (f : X ⟶ Z) (a : 𝟙_ C ⟶ A)
    (a' : 𝟙_ C ⟶ A') :
    unitInclusion X a a' ≫ extend A A' b f =
      f ⊗≫ Z ◁ ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ a') ≫ (η_ A A')†) ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ a ▷ X ⊗≫ ((A ⊗ X) ◁ a' ≫ (A ◁ f ≫ (b.β A).inv) ▷ A') ⊗≫
          Z ◁ (η_ A A')† ⊗≫ 𝟙 _ := by rw [unitInclusion, extend]; monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ X ≫ A ◁ f ≫ (b.β A).inv) ⊗≫ (Z ⊗ A) ◁ a' ⊗≫
          Z ◁ (η_ A A')† ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange_assoc, inv_natural, inv_unit, tensorHom_def]; monoidal

omit [ExactPairing A A'] in
private theorem unitInclusion_comp_dagger (a : 𝟙_ C ⟶ A) (a' : 𝟙_ C ⟶ A') :
    unitInclusion X a a' ≫ (unitInclusion X a a')† =
      𝟙 _ ⊗≫ (a ≫ a†) ▷ X ⊗≫ X ◁ (a' ≫ a'†) ⊗≫ 𝟙 _ := by
  have h : (unitInclusion X a a')† = 𝟙 _ ⊗≫ (A ⊗ X) ◁ a'† ⊗≫ a† ▷ X ⊗≫ 𝟙 _ := by
    simp [unitInclusion, monoidalComp]
  rw [h]
  calc
    _ = 𝟙 _ ⊗≫ a ▷ X ⊗≫ ((A ⊗ X) ◁ (a' ≫ a'†) ≫ a† ▷ X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [unitInclusion]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

namespace Center

/-- For every object `X` of a unitary fusion category there is an object `D` of the unitary centre,
an orthogonal direct sum of the objects `S i ⊗ (X ⊗ S' i)`, with an isometry `η : X ⟶ D` through
which every morphism from `X` to an object of the Drinfeld centre factors uniquely.
`module: induced-half-braiding.exists` -/
theorem exists_induced {n : ℕ} (S S' : Fin n → C) [∀ i, ExactPairing (S i) (S' i)]
    [∀ i, IsStandard (S i) (S' i)] (hS : ∀ i, Simple (S i))
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) (X : C) :
    ∃ (D : (Center.isUnitary C).FullSubcategory) (u : ∀ i, S i ⊗ (X ⊗ S' i) ⟶ D.obj.1)
      (η : X ⟶ D.obj.1),
      (∀ i, u i ≫ (u i)† = 𝟙 _) ∧ (∀ i j, i ≠ j → u i ≫ (u j)† = 0) ∧
      ∑ i, (u i)† ≫ u i = 𝟙 D.obj.1 ∧ η ≫ η† = 𝟙 X ∧
      ∀ (z : Center C) (f : X ⟶ z.1), ∃! g : D.obj ⟶ z, η ≫ g.f = f := by
  obtain ⟨r, hr, hε, hη⟩ := exists_evaluation_norm (S' := S') hS
  have hr' (i : Fin n) : (r i : ℂ) ≠ 0 := by exact_mod_cast (hr i).ne'
  obtain ⟨D, u, hu, hu', hu₁, hD⟩ := exists_unitary_sum (S' := S') hS hinj hall hr hε X
  obtain ⟨o, ho⟩ := hall (𝟙_ C) inferInstance
  have := hS o
  obtain ⟨ω, hω⟩ := exists_isUnitary_of_simple ho
  let ν : 𝟙_ C ⟶ S' o := η_ (S o) (S' o) ≫ ω.inv ▷ S' o ≫ (λ_ _).hom
  have hων : (λ_ (𝟙_ C)).inv ≫ (ω.hom ⊗ₘ ν) = η_ (S o) (S' o) := by
    sorry
  have hν : ν ≫ ν† = ((r o : ℂ) ^ 2) • 𝟙 _ := by
    simp [ν, hω.dagger_inv, ← hη]
  let θ : X ⟶ S o ⊗ (X ⊗ S' o) := unitInclusion X ω.hom ν
  have hθ : θ ≫ θ† = ((r o : ℂ) ^ 2) • 𝟙 X := by
    rw [unitInclusion_comp_dagger, hν, hω.dagger_hom, ω.hom_inv_id]
    simp [monoidalComp]
  -- the composite of a cup with the half-braiding only sees the summand of the unit
  have hcup (i : Fin n) : cup (S i) (S' i) X ≫ u i ▷ S i ≫ (D.obj.2.β (S i)).hom =
      ((r o : ℂ) * r i) • S i ◁ (θ ≫ u o) := by
    sorry
  sorry

end Center

end CategoryTheory
