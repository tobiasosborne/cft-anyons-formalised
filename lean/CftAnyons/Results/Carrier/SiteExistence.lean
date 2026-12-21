/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitSite
public import CftAnyons.Results.Fusion.OrthogonalDecomposition

/-!
# Existence of a unit site

The orthogonal sum of two copies of the unit inherits a unitary half-braiding from the unit.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory MonoidalPreadditive
open scoped BigOperators DaggerCategory

/-- The orthogonal sum of two copies of the tensor unit gives a unit site of power one.
`module: site-existence.exists` -/
theorem UnitSite.exists_power_eq_one {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ∃ s : UnitSite C, s.power = 1 := by
  obtain ⟨B, inclusion, hdiag, hoff, hsum⟩ := exists_orthogonal_biproduct 2 (fun _ ↦ 𝟙_ C)
  let p (b : Fin 2) (U : C) := inclusion b ▷ U
  let q (b : Fin 2) (U : C) := U ◁ inclusion b
  have hp (U : C) (b : Fin 2) : p b U ≫ (p b U)† = 𝟙 _ := by
    simp only [p, DaggerMonoidal.dagger_whiskerRight, ← comp_whiskerRight, hdiag, id_whiskerRight]
  have hq (U : C) (b : Fin 2) : q b U ≫ (q b U)† = 𝟙 _ := by
    simp only [q, DaggerMonoidal.dagger_whiskerLeft, ← whiskerLeft_comp, hdiag, whiskerLeft_id]
  have hp_zero (U : C) (b c : Fin 2) (hbc : b ≠ c) : p b U ≫ (p c U)† = 0 := by
    simp only [p, DaggerMonoidal.dagger_whiskerRight, ← comp_whiskerRight,
      hoff b c hbc, zero_whiskerRight]
  have hq_zero (U : C) (b c : Fin 2) (hbc : b ≠ c) : q b U ≫ (q c U)† = 0 := by
    simp only [q, DaggerMonoidal.dagger_whiskerLeft, ← whiskerLeft_comp,
      hoff b c hbc, whiskerLeft_zero]
  have hp_sum (U : C) : ∑ b, (p b U)† ≫ p b U = 𝟙 _ := by
    simp only [p, DaggerMonoidal.dagger_whiskerRight, ← comp_whiskerRight,
      ← sum_whiskerRight, hsum, id_whiskerRight]
  have hq_sum (U : C) : ∑ b, (q b U)† ≫ q b U = 𝟙 _ := by
    simp only [q, DaggerMonoidal.dagger_whiskerLeft, ← whiskerLeft_comp,
      ← whiskerLeft_sum, hsum, whiskerLeft_id]
  let unitBraiding : HalfBraiding (𝟙_ C) := (𝟙_ (Center C)).2
  let h (U : C) : 𝟙_ C ⊗ U ≅ U ⊗ 𝟙_ C := unitBraiding.β U
  have hh (U : C) : (h U).IsUnitary := by
    change ((λ_ U) ≪≫ (ρ_ U).symm).IsUnitary
    exact (DaggerMonoidal.leftUnitor_isUnitary U).trans
      (DaggerMonoidal.rightUnitor_isUnitary U).symm
  let e (U : C) := ∑ b, (p b U)† ≫ (h U).hom ≫ q b U
  have he_dagger (U : C) : (e U)† = ∑ b, (q b U)† ≫ (h U).inv ≫ p b U := by
    simp only [e, DaggerCategory.dagger_sum, DaggerCategory.dagger_comp,
      DaggerCategory.dagger_dagger, (hh U).dagger_hom, Category.assoc]
  have comp_sum_copies {X Y Z : C} (w : Fin 2 → (X ⟶ Y)) (f : Fin 2 → (X ⟶ Z))
      (hww : ∀ b, w b ≫ (w b)† = 𝟙 X)
      (hw_zero : ∀ b c, b ≠ c → w b ≫ (w c)† = 0) (b : Fin 2) :
      w b ≫ (∑ c, (w c)† ≫ f c) = f b := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single b]
    · rw [← Category.assoc, hww, Category.id_comp]
    · intro c _ hcb
      rw [← Category.assoc, hw_zero b c hcb.symm, Limits.zero_comp]
    · simp
  have hp_e (b : Fin 2) (U : C) : p b U ≫ e U = (h U).hom ≫ q b U :=
    comp_sum_copies (p · U) (fun c ↦ (h U).hom ≫ q c U) (hp U) (hp_zero U) b
  have hq_e (b : Fin 2) (U : C) : q b U ≫ (e U)† = (h U).inv ≫ p b U := by
    rw [he_dagger]
    exact comp_sum_copies (q · U) (fun c ↦ (h U).inv ≫ p c U) (hq U) (hq_zero U) b
  let braidIso (U : C) : B ⊗ U ≅ U ⊗ B :=
    { hom := e U
      inv := (e U)†
      hom_inv_id := by
        change (∑ b, (p b U)† ≫ (h U).hom ≫ q b U) ≫ (e U)† = 𝟙 _
        rw [Preadditive.sum_comp, ← hp_sum U]
        congr 1 with b
        simp only [Category.assoc, hq_e, Iso.hom_inv_id_assoc]
      inv_hom_id := by
        rw [he_dagger, Preadditive.sum_comp, ← hq_sum U]
        congr 1 with b
        simp only [Category.assoc, hp_e, Iso.inv_hom_id_assoc] }
  have hom_ext (U : C) {T : C} {f g : B ⊗ U ⟶ T}
      (heq : ∀ b, p b U ≫ f = p b U ≫ g) : f = g := by
    simpa only [← Category.assoc, ← Preadditive.sum_comp, hp_sum, Category.id_comp] using
      (Finset.sum_congr rfl fun b _ ↦ congrArg ((p b U)† ≫ ·) (heq b) :
        ∑ b, (p b U)† ≫ (p b U ≫ f) = ∑ b, (p b U)† ≫ (p b U ≫ g))
  let braiding : HalfBraiding B :=
    { β := braidIso
      monoidal := by
        intro U V
        apply hom_ext (U ⊗ V)
        intro b
        change p b (U ⊗ V) ≫ e (U ⊗ V) =
          inclusion b ▷ (U ⊗ V) ≫ (α_ B U V).inv ≫ e U ▷ V ≫
            (α_ U B V).hom ≫ U ◁ e V ≫ (α_ U V B).inv
        rw [hp_e, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
        change (h (U ⊗ V)).hom ≫ q b (U ⊗ V) =
          (α_ (𝟙_ C) U V).inv ≫ (p b U ≫ e U) ▷ V ≫
            (α_ U B V).hom ≫ U ◁ e V ≫ (α_ U V B).inv
        rw [hp_e, comp_whiskerRight]
        simp only [Category.assoc]
        change (h (U ⊗ V)).hom ≫ q b (U ⊗ V) =
          (α_ (𝟙_ C) U V).inv ≫ (h U).hom ▷ V ≫ (U ◁ inclusion b) ▷ V ≫
            (α_ U B V).hom ≫ U ◁ e V ≫ (α_ U V B).inv
        rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
        change (h (U ⊗ V)).hom ≫ q b (U ⊗ V) =
          (α_ (𝟙_ C) U V).inv ≫ (h U).hom ▷ V ≫ (α_ U (𝟙_ C) V).hom ≫
            U ◁ (p b V ≫ e V) ≫ (α_ U V B).inv
        rw [hp_e, whiskerLeft_comp]
        simp only [Category.assoc]
        change (h (U ⊗ V)).hom ≫ q b (U ⊗ V) =
          (α_ (𝟙_ C) U V).inv ≫ (h U).hom ▷ V ≫ (α_ U (𝟙_ C) V).hom ≫
            U ◁ (h V).hom ≫ U ◁ V ◁ inclusion b ≫ (α_ U V B).inv
        rw [associator_inv_naturality_right]
        exact unitBraiding.monoidal_assoc U V (q b (U ⊗ V))
      naturality := by
        intro U V f
        apply hom_ext U
        intro b
        change inclusion b ▷ U ≫ B ◁ f ≫ e V = p b U ≫ e U ≫ f ▷ B
        rw [← whisker_exchange_assoc, ← Category.assoc (p b U)]
        change 𝟙_ C ◁ f ≫ (p b V ≫ e V) = (p b U ≫ e U) ≫ f ▷ B
        rw [hp_e, hp_e, Category.assoc]
        change 𝟙_ C ◁ f ≫ (h V).hom ≫ q b V =
          (h U).hom ≫ U ◁ inclusion b ≫ f ▷ B
        rw [whisker_exchange]
        exact unitBraiding.naturality_assoc f (q b V) }
  let D : Center C := ⟨B, braiding⟩
  let centralInclusion (b : Fin 2) : 𝟙_ (Center C) ⟶ D := ⟨inclusion b, hp_e b⟩
  let copies (b : Fin 2) : 𝟙_ C ⟶ B ⊗ 𝟙_ C := inclusion b ≫ (ρ_ B).inv
  have hcopies (b c : Fin 2) : copies b ≫ (copies c)† = inclusion b ≫ (inclusion c)† := by
    simp only [copies, DaggerCategory.dagger_comp, DaggerCategory.dagger_rightUnitor_inv,
      Category.assoc, Iso.inv_hom_id_assoc]
  exact ⟨⟨D, fun _ ↦ rfl, centralInclusion 0, hdiag 0, 1, copies,
    ⟨fun b ↦ (hcopies b b).trans (hdiag b), fun b c hbc ↦ (hcopies b c).trans (hoff b c hbc)⟩⟩,
    rfl⟩

end CategoryTheory.Center
