/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitSite
public import CftAnyons.Defs.UnitaryFusion.Trace
public import CftAnyons.Results.Carrier.InducedHalfBraiding

/-!
# The induced object of an object that contains the unit is a unit site

Module `induced-site`. Let `X` contain the unit object. The object of the unitary centre that is
induced from `X` has a central vacancy: the adjunction turns a nonzero morphism `X ⟶ 𝟙_ C` into a
nonzero morphism to the unit of the centre, and a multiple of its adjoint is an isometry. The
underlying object contains two orthonormal copies of the unit. They come from two different summands
`S i ⊗ (X ⊗ S' i)`, or from two copies in `X` if there is only one simple object.

## Main results

* `CategoryTheory.Center.exists_isCentralVacancy_of_universal`: the central vacancy.
* `CategoryTheory.Center.UnitSite.exists_induced`: the unit site of power one.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory ComplexOrder

section Isometry

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- A multiple of a nonzero morphism from the unit object is an isometry. -/
private theorem exists_smul_comp_dagger_eq_id {A : C} {k : 𝟙_ C ⟶ A} (hk : k ≠ 0) :
    ∃ a : ℂ, (a • k) ≫ (a • k)† = 𝟙 (𝟙_ C) := by
  have h₀ : unitScalar (k ≫ k†) ≠ 0 := fun h ↦ hk <| DaggerCategory.comp_dagger_eq_zero_iff.1 <| by
    rw [← unitScalar_smul_id (k ≫ k†), h, zero_smul]
  obtain ⟨hre, him⟩ := Complex.pos_iff.1 ((unitScalar_comp_dagger_nonneg k).lt_of_ne h₀.symm)
  set c := (unitScalar (k ≫ k†)).re
  have hk' : k ≫ k† = (c : ℂ) • 𝟙 (𝟙_ C) := by
    conv_lhs => rw [← unitScalar_smul_id (k ≫ k†)]
    exact congrArg (· • 𝟙 (𝟙_ C)) (Complex.ext rfl him.symm)
  have h : (√c)⁻¹ * (√c)⁻¹ * c = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hre.le, inv_mul_cancel₀ hre.ne']
  refine ⟨((√c)⁻¹ : ℝ), ?_⟩
  rw [DaggerLinear.dagger_smul, Linear.smul_comp, Linear.comp_smul, hk', smul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h,
    Complex.ofReal_one, one_smul]

/-- Orthonormal copies of the unit in `Y` give such copies in the first tensor power of `Y`. -/
private theorem IsUnitCopies.comp_rightUnitor_inv {Y : C} {ι : Type*} {m : ι → (𝟙_ C ⟶ Y)}
    (hm : IsUnitCopies m) :
    IsUnitCopies (X := tensorPow Y 1) fun b ↦ m b ≫ (ρ_ Y).inv := by
  have h (b c : ι) : (m b ≫ (ρ_ Y).inv) ≫ (m c ≫ (ρ_ Y).inv)† = m b ≫ (m c)† := by simp
  exact ⟨fun b ↦ (h b b).trans (hm.1 b), fun b c hbc ↦ (h b c).trans (hm.2 b c hbc)⟩

/-- The coevaluation of a simple object with an isometry `𝟙_ C ⟶ X` inserted is not zero. -/
private theorem coevaluation_comp_insert_ne_zero {S S' X : C} [ExactPairing S S'] [Simple S]
    {v : 𝟙_ C ⟶ X} (hv : v ≫ v† = 𝟙 _) :
    η_ S S' ≫ S ◁ ((λ_ S').inv ≫ v ▷ S') ≠ 0 := by
  intro h
  have hη : η_ S S' = 0 := by
    have hv' : v ▷ S' ≫ v† ▷ S' = 𝟙 _ := by rw [← comp_whiskerRight, hv, id_whiskerRight]
    have := h =≫ S ◁ (v† ▷ S' ≫ (λ_ S').hom)
    simpa [← whiskerLeft_comp, reassoc_of% hv'] using this
  have key : 𝟙 S = (λ_ S).inv ≫ (η_ S S' ▷ S ≫ (α_ _ _ _).hom ≫ S ◁ ε_ S S') ≫ (ρ_ S).hom := by
    simp
  exact id_ne_zero S (by rw [key, hη]; simp)

/-- An orthogonal sum with at least two summands `S i ⊗ (X ⊗ S' i)` contains two orthonormal copies
of the unit if `X` contains the unit. -/
private theorem exists_isUnitCopies_of_two_le {n : ℕ} (hn : 2 ≤ n) {S S' : Fin n → C}
    [∀ i, ExactPairing (S i) (S' i)] (hS : ∀ i, Simple (S i)) {X Y : C} {v : 𝟙_ C ⟶ X}
    (hv : v ≫ v† = 𝟙 _) {u : ∀ i, S i ⊗ (X ⊗ S' i) ⟶ Y} (hu : ∀ i, u i ≫ (u i)† = 𝟙 _)
    (hu' : ∀ i j, i ≠ j → u i ≫ (u j)† = 0) : ∃ m : Fin 2 → (𝟙_ C ⟶ Y), IsUnitCopies m := by
  have (i : Fin n) : ∃ t : 𝟙_ C ⟶ S i ⊗ (X ⊗ S' i), t ≫ t† = 𝟙 _ :=
    have := hS i
    have ⟨a, ha⟩ := exists_smul_comp_dagger_eq_id
      (coevaluation_comp_insert_ne_zero (S := S i) (S' := S' i) hv)
    ⟨_, ha⟩
  choose t ht using this
  refine ⟨fun b ↦ t (b.castLE hn) ≫ u (b.castLE hn), fun b ↦ ?_, fun b c hbc ↦ ?_⟩
  · rw [DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hu, ht]
  · rw [DaggerCategory.dagger_comp, Category.assoc,
      reassoc_of% hu' _ _ ((Fin.castLE_injective hn).ne hbc), Limits.zero_comp, Limits.comp_zero]

end Isometry

namespace Center

/-- If every morphism `X ⟶ 𝟙_ C` factors through `η : X ⟶ D` and a morphism of the centre, and one
of them is not zero, then `D` has a central vacancy. `module: induced-site.vacancy` -/
theorem exists_isCentralVacancy_of_universal {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {X : C} {D : (Center.isUnitary C).FullSubcategory} (η : X ⟶ D.obj.1)
    (hη : ∀ f : X ⟶ 𝟙_ C, ∃ g : D.obj ⟶ 𝟙_ (Center C), η ≫ g.f = f)
    (hX : ∃ f : X ⟶ 𝟙_ C, f ≠ 0) :
    ∃ i : 𝟙_ (Center C) ⟶ D.obj, Center.IsCentralVacancy i := by
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, rfl⟩ := hη f
  have hg : g.f† ≠ 0 := fun h ↦
    hf ((congrArg (η ≫ ·) (DaggerCategory.dagger_eq_zero.1 h)).trans Limits.comp_zero)
  obtain ⟨a, ha⟩ := exists_smul_comp_dagger_eq_id hg
  exact ⟨a • daggerHom D.property (ObjectProperty.prop_unit (P := isUnitary C)) g, ha⟩

/-- The object of the unitary centre that is induced from an object `X` that contains the unit is a
unit site of power one, if there are at least two simple objects or `X` contains two copies of the
unit. `module: induced-site.exists` -/
theorem UnitSite.exists_induced {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {n : ℕ} (S S' : Fin n → C) [∀ i, ExactPairing (S i) (S' i)]
    [∀ i, IsStandard (S i) (S' i)] (hS : ∀ i, Simple (S i))
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) (X : C) (v : 𝟙_ C ⟶ X)
    (hv : v ≫ v† = 𝟙 _) (hn : 2 ≤ n ∨ ∃ w : Fin 2 → (𝟙_ C ⟶ X), IsUnitCopies w) :
    ∃ (s : UnitSite C) (u : ∀ i, S i ⊗ (X ⊗ S' i) ⟶ s.obj.1) (η : X ⟶ s.obj.1), s.power = 1 ∧
      (∀ i, u i ≫ (u i)† = 𝟙 _) ∧ (∀ i j, i ≠ j → u i ≫ (u j)† = 0) ∧
      ∑ i, (u i)† ≫ u i = 𝟙 s.obj.1 ∧ η ≫ η† = 𝟙 X ∧
      ∀ (z : Center C) (f : X ⟶ z.1), ∃! g : s.obj ⟶ z, η ≫ g.f = f := by
  obtain ⟨D, u, η, hu, hu', hu₁, hη, huniv⟩ := Center.exists_induced S S' hS hinj hall X
  have hv₀ : v† ≠ 0 := fun h ↦ id_ne_zero (𝟙_ C) (by rw [← hv, h, Limits.comp_zero])
  obtain ⟨i, hi⟩ := exists_isCentralVacancy_of_universal η
    (fun f ↦ (huniv (𝟙_ (Center C)) f).exists) ⟨v†, hv₀⟩
  have hcopies : ∃ m : Fin 2 → (𝟙_ C ⟶ D.obj.1), IsUnitCopies m := by
    obtain hn | ⟨w, hw⟩ := hn
    · exact exists_isUnitCopies_of_two_le hn hS hv hu hu'
    · have h (b c : Fin 2) : (w b ≫ η) ≫ (w c ≫ η)† = w b ≫ (w c)† := by simp [reassoc_of% hη]
      exact ⟨fun b ↦ w b ≫ η, fun b ↦ (h b b).trans (hw.1 b),
        fun b c hbc ↦ (h b c).trans (hw.2 b c hbc)⟩
  obtain ⟨m, hm⟩ := hcopies
  exact ⟨⟨D.obj, D.property, i, hi, 1, _, hm.comp_rightUnitor_inv⟩, u, η, rfl, hu, hu', hu₁, hη,
    huniv⟩

end Center

end CategoryTheory
