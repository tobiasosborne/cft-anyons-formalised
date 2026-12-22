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

* `CategoryTheory.exists_standard_representatives`: pairwise non-isomorphic representatives of the
  simple objects with standard duals exist.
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

/-- A functor `G` is a right adjoint if every object `X` has a morphism `η : X ⟶ G.obj Y` through
which every morphism `X ⟶ G.obj Z` factors uniquely. -/
private theorem Functor.isRightAdjoint_of_existsUnique {C : Type*} {D : Type*} [Category* C]
    [Category* D] (G : D ⥤ C) (h : ∀ X : C, ∃ (Y : D) (η : X ⟶ G.obj Y),
      ∀ (Z : D) (f : X ⟶ G.obj Z), ∃! g : Y ⟶ Z, η ≫ G.map g = f) : G.IsRightAdjoint := by
  rw [isRightAdjoint_iff_hasInitial_structuredArrow]
  intro X
  obtain ⟨Y, η, h⟩ := h X
  choose g hg huniq using h
  exact (Limits.IsInitial.ofUniqueHom (X := StructuredArrow.mk η)
    (fun A ↦ StructuredArrow.homMk (g A.right A.hom) (hg _ _))
    fun A m ↦ StructuredArrow.ext _ _ (huniq _ _ _ (StructuredArrow.w m))).hasInitial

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

section Sum

variable {n : ℕ} {S S' : Fin n → C} [∀ i, ExactPairing (S i) (S' i)] {X : C} {r : Fin n → ℝ}
  {D : (Center.isUnitary C).FullSubcategory} {u : ∀ i, S i ⊗ (X ⊗ S' i) ⟶ D.obj.1}

/-- The representative `S o` of the unit object, a unitary `ω` onto it and its dual morphism `ν`. -/
private theorem exists_unit_morphisms (hS : ∀ i, Simple (S i))
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i))
    (hη : ∀ i, η_ (S i) (S' i) ≫ (η_ (S i) (S' i))† = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C)) :
    ∃ (o : Fin n) (ω : 𝟙_ C ≅ S o) (ν : 𝟙_ C ⟶ S' o), ω.IsUnitary ∧
      (λ_ (𝟙_ C)).inv ≫ (ω.hom ⊗ₘ ν) = η_ (S o) (S' o) ∧
      ν ▷ S o ≫ ε_ (S o) (S' o) = (λ_ _).hom ≫ ω.inv ∧
      ν ≫ ν† = ((r o : ℂ) ^ 2) • 𝟙 _ ∧ ∀ j, j ≠ o → ∀ q : 𝟙_ C ⟶ S' j, q = 0 := by
  obtain ⟨o, ho⟩ := hall (𝟙_ C) inferInstance
  have := hS o
  obtain ⟨ω, hω⟩ := exists_isUnitary_of_simple ho
  refine ⟨o, ω, η_ (S o) (S' o) ≫ ω.inv ▷ S' o ≫ (λ_ _).hom, hω, ?_, ?_, ?_, fun j hj q ↦ ?_⟩
  · have : ω.inv ▷ S' o ≫ (λ_ _).hom ≫ (λ_ _).inv ≫ ω.hom ▷ S' o = 𝟙 _ := by simp
    calc
      _ = η_ (S o) (S' o) ≫ ω.inv ▷ S' o ≫ (λ_ _).hom ≫ (λ_ _).inv ≫ ω.hom ▷ S' o := by
        simp only [tensorHom_def']
        monoidal
      _ = _ := by rw [this, Category.comp_id]
  · calc
      _ = 𝟙 _ ⊗≫ η_ (S o) (S' o) ▷ S o ⊗≫ (ω.inv ▷ (S' o ⊗ S o) ≫ 𝟙_ C ◁ ε_ (S o) (S' o)) ⊗≫
            𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ (S o) (S' o) ▷ S o ⊗≫ S o ◁ ε_ (S o) (S' o)) ⊗≫ ω.inv := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  · simp [hω.dagger_inv, ← hη]
  · refine whiskerRight_comp_evaluation_injective (X := S j) ?_
    have h := eq_zero_of_ne_label hS hinj hj ((λ_ _).inv ≫ (q ▷ S j ≫ ε_ _ _) ≫ ω.hom)
    have h' : q ▷ S j ≫ ε_ (S j) (S' j) = 0 := by
      rw [← cancel_mono ω.hom, ← cancel_epi (λ_ (S j)).inv, h]; simp
    simpa using h'

/-- The rotation of the unitary `S i ⟶ S i ⊗ S o` factors through the unit. -/
private theorem rotate_unit {A A' B B' : C} [ExactPairing A A'] [ExactPairing B B'] {ω : 𝟙_ C ≅ B}
    (hω : ω.IsUnitary) {ν : 𝟙_ C ⟶ B'} (hν : ν ▷ B ≫ ε_ B B' = (λ_ _).hom ≫ ω.inv) :
    rotate A' B' ((ρ_ A).inv ≫ A ◁ ω.hom)† = ε_ A A' ≫ ν := by
  refine whiskerRight_comp_evaluation_injective (X := B) ?_
  simp only [rotate_comp_evaluation, comp_whiskerRight, Category.assoc, hν]
  calc
    _ = 𝟙 _ ⊗≫ ((A' ⊗ A) ◁ ω.inv ≫ ε_ A A' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      simp only [DaggerCategory.dagger_comp, DaggerMonoidal.dagger_whiskerLeft,
        hω.dagger_hom, DaggerCategory.dagger_rightUnitor_inv]
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The formula of `Center.exists_unitary_sum` for the half-braiding of `D`. -/
private def HasBlocks (r : Fin n → ℝ) (D : (Center.isUnitary C).FullSubcategory)
    (u : ∀ i, S i ⊗ (X ⊗ S' i) ⟶ D.obj.1) : Prop :=
  ∀ (W : C) (j : Fin n) {K : Type} [Fintype K] (c : K → Fin n) (α : ∀ k, S (c k) ⟶ W ⊗ S j),
    ∑ k, (α k)† ≫ α k = 𝟙 _ → (D.obj.2.β W).hom ≫ W ◁ (u j)† =
      ∑ k, ((r j : ℂ) / r (c k)) • (u (c k))† ▷ W ≫ (α_ _ _ _).hom ≫
        S (c k) ◁ (α_ _ _ _).hom ≫ (α k ⊗ₘ X ◁ rotate (S' (c k)) (S' j) (α k)†) ≫ (α_ _ _ _).hom

/-- After a cup on the summand `i` the half-braiding with `S i` has values in the summand of the
unit object only. -/
private theorem cup_comp_braiding (hS : ∀ i, Simple (S i))
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) (hr : ∀ i, (r i : ℂ) ≠ 0)
    (hε : ∀ i, (ε_ (S i) (S' i))† ≫ ε_ (S i) (S' i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C))
    (hu : ∀ i, u i ≫ (u i)† = 𝟙 _) (hu' : ∀ i j, i ≠ j → u i ≫ (u j)† = 0)
    (hu₁ : ∑ i, (u i)† ≫ u i = 𝟙 D.obj.1) (hD : HasBlocks r D u) {o : Fin n} {ω : 𝟙_ C ≅ S o}
    {ν : 𝟙_ C ⟶ S' o} (hω : ω.IsUnitary) (hν : ν ▷ S o ≫ ε_ (S o) (S' o) = (λ_ _).hom ≫ ω.inv)
    (hunit : ∀ j, j ≠ o → ∀ q : 𝟙_ C ⟶ S' j, q = 0) (i : Fin n) :
    cup (S i) (S' i) X ≫ u i ▷ S i ≫ (D.obj.2.β (S i)).hom =
      ((r o : ℂ) * r i) • S i ◁ (unitInclusion X ω.hom ν ≫ u o) := by
  refine eq_of_forall_comp (sum_whiskerLeft_eq_id hu₁ _) fun j ↦ ?_
  by_cases hj : j = o
  · subst hj
    -- use the frame of `S i ⊗ S j` that consists of one unitary
    let α : S i ⟶ S i ⊗ S j := (ρ_ (S i)).inv ≫ S i ◁ ω.hom
    have hα : α† ≫ α = 𝟙 _ := by simp [α, hω.dagger_hom, ← whiskerLeft_comp]
    have hθα : 𝟙 _ ⊗≫ α ▷ X ⊗≫ ((S i ⊗ S j) ⊗ X) ◁ ν ⊗≫ 𝟙 _ =
        S i ◁ unitInclusion X ω.hom ν := by
      simp only [α, unitInclusion]; monoidal
    have hr₁ : (r j : ℂ) / r i * (r i : ℂ) ^ 2 = r j * r i := by field_simp [hr i]
    rw [Category.assoc, Category.assoc,
      hD (S i) j (K := Unit) (fun _ ↦ i) (fun _ ↦ α) (by simpa using hα), Fintype.sum_unique,
      Linear.comp_smul, Linear.comp_smul, ← comp_whiskerRight_assoc, hu, id_whiskerRight,
      Category.id_comp, cup_comp_block, rotate_unit hω hν, reassoc_of% hε i, Linear.smul_comp,
      Category.id_comp, Linear.smul_comp, ← whiskerLeft_comp, Category.assoc, hu,
      Category.comp_id, ← hθα, ← hr₁, mul_smul]
    simp [monoidalComp, -Complex.coe_smul]
  · have hzero (i' : Fin n) (x : S i' ⟶ S i ⊗ S j) : cup (S i) (S' i) X ≫ u i ▷ S i ≫
        (u i')† ▷ S i ≫ (α_ _ _ _).hom ≫ S i' ◁ (α_ _ _ _).hom ≫
          (x ⊗ₘ X ◁ rotate (S' i') (S' j) x†) ≫ (α_ _ _ _).hom = 0 := by
      by_cases hi : i = i'
      · subst hi
        rw [← comp_whiskerRight_assoc, hu, id_whiskerRight, Category.id_comp, cup_comp_block,
          hunit j hj (_ ≫ rotate _ _ x†)]
        simp [monoidalComp]
      · rw [← comp_whiskerRight_assoc, hu' i i' hi]
        simp
    obtain ⟨m, c, α, -, -, hα⟩ := exists_frame hS hall (S i ⊗ S j)
    rw [Category.assoc, Category.assoc, hD (S i) j c α hα, Linear.smul_comp, ← whiskerLeft_comp,
      Category.assoc, hu' o j (Ne.symm hj)]
    simp [Preadditive.comp_sum, hzero]

/-- A morphism whose restriction to the summand `i` is the extension of `f`, with a coefficient
proportional to `r i`, commutes with the half-braidings. -/
private theorem braiding_inv_comp_extension (hS : ∀ i, Simple (S i))
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) (hr : ∀ i, (r i : ℂ) ≠ 0)
    (hu₁ : ∑ i, (u i)† ≫ u i = 𝟙 D.obj.1) (hD : HasBlocks r D u) {Z : C} (b : HalfBraiding Z)
    (f : X ⟶ Z) {g : D.obj.1 ⟶ Z} {s : ℂ}
    (hg : ∀ i, u i ≫ g = (s * r i) • extend (S i) (S' i) b f) (U : C) :
    (D.obj.2.β U).inv ≫ g ▷ U = U ◁ g ≫ (b.β U).inv := by
  refine eq_of_forall_comp_left (sum_whiskerLeft_eq_id hu₁ _) fun j ↦ ?_
  obtain ⟨m, c, α, -, -, hα⟩ := exists_frame hS hall (U ⊗ S j)
  have h := congrArg DaggerCategory.dagger (hD U j c α hα)
  rw [DaggerCategory.dagger_comp, DaggerMonoidal.dagger_whiskerLeft,
    DaggerCategory.dagger_dagger, (D.property U).dagger_hom] at h
  have hr₁ (k : Fin m) : (r j : ℂ) / r (c k) * (s * r (c k)) = s * r j := by
    field_simp [hr (c k)]
  have hstar (k : Fin m) : star ((r j : ℂ) / r (c k)) = r j / r (c k) := by simp
  rw [reassoc_of% h, ← whiskerLeft_comp_assoc, hg j]
  calc
    _ = ∑ k, (s * r j) • (α_ _ _ _).inv ≫ ((α k)† ≫ α k) ▷ _ ≫ (α_ _ _ _).hom ≫
          U ◁ extend (S j) (S' j) b f ≫ (b.β U).inv := by
      simp only [DaggerCategory.dagger_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [DaggerLinear.dagger_smul, hstar, DaggerCategory.dagger_comp,
        DaggerMonoidal.dagger_whiskerRight, DaggerCategory.dagger_dagger, Linear.smul_comp,
        Category.assoc, ← comp_whiskerRight, hg, MonoidalLinear.smul_whiskerRight,
        Linear.comp_smul, smul_smul, hr₁, dagger_block_comp_extend]
    _ = _ := by
      simp only [← Finset.smul_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        ← sum_whiskerRight, hα]
      simp

/-- A morphism of the centre is determined on every summand by its composite `f` with the unit of
the adjunction. -/
private theorem comp_eq_extend {o : Fin n} {θ : X ⟶ S o ⊗ (X ⊗ S' o)} {z : Center C} (g : D.obj ⟶ z)
    {i : Fin n} (hcup : cup (S i) (S' i) X ≫ u i ▷ S i ≫ (D.obj.2.β (S i)).hom =
      ((r o : ℂ) * r i) • S i ◁ (θ ≫ u o)) {f : X ⟶ z.1} (hg : θ ≫ u o ≫ g.f = (r o : ℂ) • f) :
    u i ≫ g.f = ((r o : ℂ) * r i * r o) • extend (S i) (S' i) z.2 f := by
  have h₁ := hcup =≫ S i ◁ g.f
  rw [Category.assoc, Category.assoc, ← g.comm, Linear.smul_comp, ← whiskerLeft_comp,
    Category.assoc, hg, MonoidalLinear.whiskerLeft_smul, smul_smul] at h₁
  have h : cup (S i) (S' i) X ≫ (u i ≫ g.f) ▷ S i =
      ((r o : ℂ) * r i * r o) • S i ◁ f ≫ (z.2.β (S i)).inv := by
    rw [← cancel_mono (z.2.β (S i)).hom, comp_whiskerRight, Category.assoc, Category.assoc, h₁]
    simp [-Complex.coe_smul]
  rw [eq_close_cup (A' := S' i) (u i ≫ g.f), h]
  simp [extend, monoidalComp, -Complex.coe_smul]

end Sum

/-- A unitary fusion category has finitely many pairwise non-isomorphic simple objects with standard
duals that represent all simple objects. `module: induced-half-braiding.representatives` -/
theorem exists_standard_representatives (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ∃ (n : ℕ) (S S' : Fin n → C) (p : ∀ i, ExactPairing (S i) (S' i)),
      (∀ i, Simple (S i)) ∧ (∀ i, @IsStandard C _ _ _ (S i) (S' i) (p i)) ∧
      (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧ ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i) := by
  classical
  obtain ⟨m, T, hT, hall⟩ := IsFiniteLinearCategory.exists_simple_representatives (K := ℂ) (C := C)
  -- keep the first representative of every isomorphism class
  let I := {a : Fin m // ∀ b < a, ¬ Nonempty (T b ≅ T a)}
  let ι := (Fintype.equivFin I).symm
  choose S' p hp using fun i ↦ hasStandardDuals C (T (ι i))
  refine ⟨Fintype.card I, fun i ↦ T (ι i), S', p, fun i ↦ hT _, hp, fun i j ⟨h⟩ ↦ ?_,
    fun s hs ↦ ?_⟩
  · refine ι.injective (Subtype.ext ?_)
    rcases lt_trichotomy (ι i).1 (ι j).1 with hij | hij | hij
    · exact absurd ⟨h⟩ ((ι j).2 _ hij)
    · exact hij
    · exact absurd ⟨h.symm⟩ ((ι i).2 _ hij)
  · obtain ⟨a, ha, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin m))
      {a | Nonempty (s ≅ T a)} (hall s hs)
    let a' : I := ⟨a, fun b hb ⟨h⟩ ↦ hmin b (ha.map (· ≪≫ h.symm)) hb⟩
    exact ⟨ι.symm a', by simpa using ha⟩

namespace Center

/-- For every object `X` of a unitary fusion category there is an object `D` of the unitary centre,
an orthogonal direct sum of the objects `S i ⊗ (X ⊗ S' i)`, with an isometry `η : X ⟶ D` through
which every morphism from `X` to an object of the Drinfeld centre factors uniquely.
`module: induced-half-braiding.exists` -/
theorem exists_induced {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {n : ℕ} (S S' : Fin n → C) [∀ i, ExactPairing (S i) (S' i)]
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
  obtain ⟨o, ω, ν, hω, hων, hνε, hν, hunit⟩ := exists_unit_morphisms (S' := S') hS hinj hall hη
  have hcup := cup_comp_braiding hS hall hr' hε hu hu' hu₁ hD hω hνε hunit
  let θ : X ⟶ S o ⊗ (X ⊗ S' o) := unitInclusion X ω.hom ν
  refine ⟨D, u, (r o : ℂ)⁻¹ • θ ≫ u o, hu, hu', hu₁, ?_, fun z f ↦ ?_⟩
  · have hθ : θ ≫ θ† = ((r o : ℂ) ^ 2) • 𝟙 X := by
      rw [unitInclusion_comp_dagger, hν, hω.dagger_hom, ω.hom_inv_id]
      simp [monoidalComp]
    have : θ ≫ u o ≫ (u o)† ≫ θ† = ((r o : ℂ) ^ 2) • 𝟙 X := by rw [reassoc_of% hu o, hθ]
    simp [this, smul_smul, pow_two, hr' o, -Complex.coe_smul]
  have huniq (g : D.obj ⟶ z) (hg : ((r o : ℂ)⁻¹ • θ ≫ u o) ≫ g.f = f) (i : Fin n) :
      u i ≫ g.f = ((r o : ℂ) * r i * r o) • extend (S i) (S' i) z.2 f :=
    comp_eq_extend g (hcup i) (by rw [← hg]; simp [θ, smul_smul, hr' o, -Complex.coe_smul])
  let g : D.obj.1 ⟶ z.1 :=
    ∑ i, (((r o : ℂ) ^ 2)⁻¹ * r i) • (u i)† ≫ extend (S i) (S' i) z.2 f
  have hg (i : Fin n) :
      u i ≫ g = (((r o : ℂ) ^ 2)⁻¹ * r i) • extend (S i) (S' i) z.2 f := by
    simp only [g, Preadditive.comp_sum, Linear.comp_smul]
    rw [Finset.sum_eq_single i]
    · rw [reassoc_of% hu i]
    · intro j _ hj
      rw [reassoc_of% hu' i j hj.symm, Limits.zero_comp, smul_zero]
    · simp
  let g₁ : D.obj ⟶ z := ⟨g, fun U ↦ by
    rw [← Iso.eq_comp_inv, Category.assoc,
      ← braiding_inv_comp_extension hS hall hr' hu₁ hD z.2 f hg, Iso.hom_inv_id_assoc]⟩
  have hηg : ((r o : ℂ)⁻¹ • θ ≫ u o) ≫ g₁.f = f := by
    have h : θ ≫ extend (S o) (S' o) z.2 f = ((r o : ℂ) ^ 2) • f := by
      have := unitInclusion_comp_extend z.2 f ω.hom ν
      rw [reassoc_of% hων, hη] at this
      rw [this]; simp [monoidalComp, -Complex.coe_smul]
    have hr₁ : (r o : ℂ)⁻¹ * (((r o : ℂ) ^ 2)⁻¹ * r o * (r o : ℂ) ^ 2) = 1 := by
      field_simp [hr' o]
    simp [g₁, hg, h, smul_smul, hr₁, -Complex.coe_smul]
  refine ⟨g₁, hηg, fun g' hg' ↦ Center.ext _ _ (eq_of_forall_comp_left hu₁ fun i ↦ ?_)⟩
  rw [huniq g' hg', huniq g₁ hηg]

variable (C)

/-- The object of `exists_induced` is a free object on `X` for all objects of the Drinfeld
centre. -/
private theorem exists_free (X : C) :
    ∃ (D : (Center.isUnitary C).FullSubcategory) (η : X ⟶ D.obj.1),
      ∀ (z : Center C) (f : X ⟶ z.1), ∃! g : D.obj ⟶ z, η ≫ g.f = f := by
  obtain ⟨n, S, S', p, hS, hp, hinj, hall⟩ := exists_standard_representatives C
  obtain ⟨D, -, η, -, -, -, -, h⟩ := exists_induced S S' hS hinj hall X
  exact ⟨D, η, h⟩

/-- The forgetful functor from the Drinfeld centre of a unitary fusion category has a left adjoint.
`module: induced-half-braiding.adjoint` -/
theorem isRightAdjoint_forget (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    (Center.forget C).IsRightAdjoint :=
  Functor.isRightAdjoint_of_existsUnique _ fun X ↦
    have ⟨D, η, h⟩ := exists_free C X
    ⟨D.obj, η, h⟩

/-- The forgetful functor from the unitary centre of a unitary fusion category has a left adjoint.
`module: induced-half-braiding.unitary_adjoint` -/
theorem isRightAdjoint_ι_comp_forget (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ((Center.isUnitary C).ι ⋙ Center.forget C).IsRightAdjoint :=
  Functor.isRightAdjoint_of_existsUnique _ fun X ↦ by
    obtain ⟨D, η, h⟩ := exists_free C X
    refine ⟨D, η, fun z f ↦ ?_⟩
    obtain ⟨g, hg, huniq⟩ := h z.obj f
    exact ⟨ObjectProperty.homMk g, hg, fun g' hg' ↦
      ObjectProperty.hom_ext _ (huniq g'.hom hg')⟩

end Center

end CategoryTheory
