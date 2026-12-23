/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.CentreFusion

/-!
# The multiplicities of the punctures in the ring with a seam

Module `centre-multiplicity-count`. The states of a ring with the word `X` and the seam `d` are as
many as the pairs of a morphism `z ⟶ X` and a morphism `d ⟶ z`, summed over the simple objects `z`
of the unitary centre. The proof uses the left adjoint of the forgetful functor of the centre and no
dimension of the centre.

## Main results

* `CategoryTheory.Center.sum_finrank_seam`: the count.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing Center
open scoped DaggerCategory TensorProduct

section Sums

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A]
  [∀ X Y : A, FiniteDimensional ℂ (X ⟶ Y)] {ι : Type*} [Fintype ι] {T : ι → A} {B : A}
  {a : ∀ i, T i ⟶ B} {b : ∀ i, B ⟶ T i}

/-- The dimension of the morphisms into a direct sum. -/
private theorem finrank_hom_to_sum (hab : ∀ i, a i ≫ b i = 𝟙 _)
    (hab' : ∀ i j, i ≠ j → a i ≫ b j = 0) (h : ∑ i, b i ≫ a i = 𝟙 B) (X : A) :
    Module.finrank ℂ (X ⟶ B) = ∑ i, Module.finrank ℂ (X ⟶ T i) := by
  classical
  let e : (X ⟶ B) ≃ₗ[ℂ] ∀ i, X ⟶ T i :=
    { LinearMap.pi fun i ↦ Linear.rightComp ℂ X (b i) with
      invFun := fun p ↦ ∑ i, p i ≫ a i
      left_inv := fun g ↦ by simpa [Preadditive.comp_sum] using g ≫= h
      right_inv := fun p ↦ funext fun j ↦ by
        change (∑ i, p i ≫ a i) ≫ b j = p j
        rw [Preadditive.sum_comp, Finset.sum_eq_single j]
        · rw [Category.assoc, hab, Category.comp_id]
        · intro i _ hij
          rw [Category.assoc, hab' i j hij, Limits.comp_zero]
        · simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

/-- The dimension of the morphisms out of a direct sum. -/
private theorem finrank_hom_from_sum (hab : ∀ i, a i ≫ b i = 𝟙 _)
    (hab' : ∀ i j, i ≠ j → a i ≫ b j = 0) (h : ∑ i, b i ≫ a i = 𝟙 B) (X : A) :
    Module.finrank ℂ (B ⟶ X) = ∑ i, Module.finrank ℂ (T i ⟶ X) := by
  classical
  let e : (B ⟶ X) ≃ₗ[ℂ] ∀ i, T i ⟶ X :=
    { LinearMap.pi fun i ↦ Linear.leftComp ℂ X (a i) with
      invFun := fun p ↦ ∑ i, b i ≫ p i
      left_inv := fun g ↦ by simpa [Preadditive.sum_comp] using h =≫ g
      right_inv := fun p ↦ funext fun j ↦ by
        change a j ≫ ∑ i, b i ≫ p i = p j
        rw [Preadditive.comp_sum, Finset.sum_eq_single j]
        · rw [← Category.assoc, hab, Category.id_comp]
        · intro i _ hij
          rw [← Category.assoc, hab' j i hij.symm, Limits.zero_comp]
        · simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

end Sums

/-- The adjoint identifies the dimensions of `X ⟶ Y` and `Y ⟶ X`. -/
private theorem finrank_hom_comm {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A]
    [DaggerCategory A] [DaggerPreadditive A] [DaggerLinear ℂ A] (X Y : A) :
    Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ (Y ⟶ X) :=
  congrArg Cardinal.toNat <| rank_eq_of_equiv_equiv (starRingEnd ℂ)
    { toFun f := f†
      invFun f := f†
      left_inv := DaggerCategory.dagger_dagger
      right_inv := DaggerCategory.dagger_dagger
      map_add' := DaggerPreadditive.dagger_add }
    (starRingAut (R := ℂ)).bijective fun c f ↦ DaggerLinear.dagger_smul c f

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {n : ℕ} (S S' : Fin n → C) [∀ i, ExactPairing (S i) (S' i)] [∀ i, IsStandard (S i) (S' i)]
  (hS : ∀ i, Simple (S i)) (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
  (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i))
  {m : ℕ} (Z : Fin m → (Center.isUnitary C).FullSubcategory)
  (hZ : ∀ i, Simple (Z i)) (hZinj : ∀ i j, Nonempty (Z i ≅ Z j) → i = j)
  (hZall : ∀ z : (Center.isUnitary C).FullSubcategory, Simple z → ∃ i, Nonempty (z ≅ Z i))

include hZ hZinj hZall in
/-- The multiplicity of a simple object `z` of the unitary centre in `w` is the dimension of
`w ⟶ z`. This counts the morphisms from an object of the category to `w`. -/
private theorem finrank_hom_centre (d : C) (w : (Center.isUnitary C).FullSubcategory) :
    Module.finrank ℂ (d ⟶ w.obj.1) =
      ∑ j, Module.finrank ℂ (w ⟶ Z j) * Module.finrank ℂ (d ⟶ (Z j).obj.1) := by
  classical
  have := Center.isUnitaryFusionCategory C
  have := Center.finiteDimensional_hom (C := C)
  obtain ⟨n, T, u, hT, hu, hu', hu₁⟩ := (Center.exists_simple_objects C).2.1 w
  have hF := congrArg (fun f ↦ ((Center.isUnitary C).ι ⋙ Center.forget C).map f) hu₁
  rw [Functor.map_sum] at hF
  rw [finrank_hom_to_sum (T := fun k ↦ (T k).obj.1) (a := fun k ↦ (u k).hom.f)
    (b := fun k ↦ ((u k)†).hom.f) (fun k ↦ congrArg (fun f ↦ f.hom.f) (hu k))
    (fun k l hkl ↦ congrArg (fun f ↦ f.hom.f) (hu' k l hkl)) hF d]
  simp_rw [finrank_hom_from_sum hu hu' hu₁, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have := hT k
  obtain ⟨j, ⟨e⟩⟩ := hZall (T k) (hT k)
  rw [Finset.sum_eq_single j]
  · have := hZ j
    rw [(finrank_hom_simple_simple_eq_one_iff ℂ (T k) (Z j)).2 ⟨e⟩, one_mul]
    exact (Linear.homCongr ℂ (Iso.refl d)
      (((Center.isUnitary C).ι ⋙ Center.forget C).mapIso e)).finrank_eq
  · intro i _ hij
    have := hZ i
    rw [(finrank_hom_simple_simple_eq_zero_iff ℂ (T k) (Z i)).2
      ⟨fun e' ↦ hij (hZinj i j ⟨e'.symm ≪≫ e⟩)⟩, zero_mul]
  · simp

/-- Bending the strand `Y` on the right keeps the dimension. -/
private theorem finrank_hom_tensor_right (X Y Y' W : C) [ExactPairing Y Y'] :
    Module.finrank ℂ (X ⊗ Y ⟶ W) = Module.finrank ℂ (X ⟶ W ⊗ Y') :=
  LinearEquiv.finrank_eq
    { tensorRightHomEquiv X Y Y' W with
      map_add' := fun f g ↦ by simp [tensorRightHomEquiv]
      map_smul' := fun c f ↦ by simp [tensorRightHomEquiv] }

include hS hinj hall hZ hZinj hZall in
/-- The dimension of the space of the ring with a seam, as a sum over the simple objects of the
unitary centre. `module: centre-multiplicity-count.count` -/
theorem Center.sum_finrank_seam (d X : C) :
    ∑ i, Module.finrank ℂ (d ⊗ S i ⟶ S i ⊗ X) =
      ∑ j, Module.finrank ℂ ((Z j).obj.1 ⟶ X) * Module.finrank ℂ (d ⟶ (Z j).obj.1) := by
  choose S' _ _ using fun i ↦ hasStandardDuals C (S i)
  obtain ⟨D, u, η, hu, hu', hu₁, -, hD⟩ := Center.exists_induced S S' hS hinj hall X
  have hleft (i : Fin n) : Module.finrank ℂ (d ⊗ S i ⟶ S i ⊗ X) =
      Module.finrank ℂ (d ⟶ S i ⊗ (X ⊗ S' i)) := by
    rw [finrank_hom_tensor_right d (S i) (S' i)]
    exact (Linear.homCongr ℂ (Iso.refl d) (α_ (S i) X (S' i))).finrank_eq
  have hright (j : Fin m) : Module.finrank ℂ (D ⟶ Z j) =
      Module.finrank ℂ ((Z j).obj.1 ⟶ X) := by
    rw [finrank_hom_comm (Z j).obj.1 X]
    let L : (D ⟶ Z j) →ₗ[ℂ] (X ⟶ (Z j).obj.1) := Linear.leftComp ℂ _ η ∘ₗ
      ((Center.isUnitary C).ι ⋙ Center.forget C).mapLinearMap ℂ
    refine (LinearEquiv.ofBijective L ⟨fun f g hfg ↦ ?_, fun f ↦ ?_⟩).finrank_eq
    · exact ObjectProperty.hom_ext _ ((hD (Z j).obj (L g)).unique hfg rfl)
    · obtain ⟨g, hg, -⟩ := hD (Z j).obj f
      exact ⟨ObjectProperty.homMk g, hg⟩
  simp_rw [hleft, ← hright]
  rw [← finrank_hom_to_sum hu hu' hu₁ d]
  exact finrank_hom_centre Z hZ hZinj hZall d D

end CategoryTheory
