/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitaryCentre
public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.FusionCategory
public import CftAnyons.Results.Fusion.SphericalTrace
public import CftAnyons.Results.Fusion.StandardDuals

/-!
# Dual half-braidings

Module `dual-half-braiding`. A standard pairing lifts to an exact pairing in the unitary centre.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ExactPairing

open scoped DaggerCategory

/-- For standard pairings the transpose commutes with the adjoint, `(fᵛ)† = (f†)ᵛ`
(Penneys, Prop. 3.9 (1)). It is the step `dagger_transpose` of `spherical-trace`.
`module: dual-half-braiding.transpose_dagger` -/
theorem transpose_dagger {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {X Y X' Y' : C}
    [ExactPairing X X'] [ExactPairing Y Y'] [IsStandard X X'] [IsStandard Y Y'] (f : X ⟶ Y) :
    (transpose X' Y' f)† = transpose Y' X' f† :=
  dagger_transpose f

end CategoryTheory.ExactPairing

namespace CategoryTheory.HalfBraiding

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem inv_natural {E X Y : C} (e : HalfBraiding E) (f : X ⟶ Y) :
    (f ▷ E) ≫ (e.β Y).inv = (e.β X).inv ≫ E ◁ f := by
  rw [← cancel_epi (e.β X).hom, ← cancel_mono (e.β Y).hom]
  simp [← e.naturality_assoc]

private theorem inv_tensor {E : C} (e : HalfBraiding E) (X Y : C) :
    (e.β (X ⊗ Y)).inv =
      𝟙 _ ⊗≫ X ◁ (e.β Y).inv ⊗≫ (e.β X).inv ▷ Y ⊗≫ 𝟙 _ := by
  rw [← cancel_mono (e.β (X ⊗ Y)).hom, Iso.inv_hom_id, e.monoidal]
  simp [monoidalComp, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]

private theorem hom_unit {E : C} (e : HalfBraiding E) :
    (e.β (𝟙_ C)).hom = (ρ_ E).hom ≫ (λ_ E).inv := by
  let f := (e.β (𝟙_ C)).hom
  have h := e.naturality (λ_ (𝟙_ C)).hom
  rw [e.monoidal] at h
  have hh : f = f ⊗≫ f := by
    calc
      f = 𝟙 _ ⊗≫ (E ◁ (λ_ (𝟙_ C)).hom ≫ (e.β (𝟙_ C)).hom) := by
        dsimp [f]
        monoidal
      _ = _ := by rw [h]; dsimp [f]; monoidal
  rw [← cancel_epi ((e.β (𝟙_ C)).hom ≫ (λ_ E).hom ≫ (ρ_ E).inv)]
  change (f ≫ (λ_ E).hom ≫ (ρ_ E).inv) ≫ f = _
  calc
    _ = f ⊗≫ f := by monoidal
    _ = f := hh.symm
    _ = _ := by dsimp [f]; monoidal

private def dualHom {E E' : C} [ExactPairing E E'] (e : HalfBraiding E) (X : C) :
    E' ⊗ X ⟶ X ⊗ E' :=
  𝟙 _ ⊗≫ (E' ⊗ X) ◁ η_ E E' ⊗≫ E' ◁ (e.β X).inv ▷ E' ⊗≫
    ε_ E E' ▷ (X ⊗ E') ⊗≫ 𝟙 _

private theorem dualHom_cup {E E' : C} [ExactPairing E E'] (e : HalfBraiding E) (X : C) :
    𝟙 X ⊗≫ η_ E E' ▷ X ⊗≫ E ◁ dualHom (E' := E') e X =
      𝟙 X ⊗≫ X ◁ η_ E E' ⊗≫ (e.β X).inv ▷ E' ⊗≫ 𝟙 _ := by
  have h :
      dualHom (E' := E') e X = (tensorLeftHomEquiv X E E' (X ⊗ E')).symm
        (𝟙 X ⊗≫ X ◁ η_ E E' ⊗≫ (e.β X).inv ▷ E' ⊗≫ 𝟙 _) := by
    dsimp [dualHom, tensorLeftHomEquiv]
    monoidal
  have k := (tensorLeftHomEquiv X E E' (X ⊗ E')).apply_symm_apply
    (𝟙 X ⊗≫ X ◁ η_ E E' ⊗≫ (e.β X).inv ▷ E' ⊗≫ 𝟙 _)
  rw [← h] at k
  exact Eq.trans (by dsimp [tensorLeftHomEquiv]; monoidal) k

private theorem dualHom_cap {E E' : C} [ExactPairing E E'] (e : HalfBraiding E) (X : C) :
    𝟙 ((E' ⊗ X) ⊗ E) ⊗≫ dualHom (E' := E') e X ▷ E ⊗≫ X ◁ ε_ E E' ⊗≫ 𝟙 X =
      𝟙 _ ⊗≫ E' ◁ (e.β X).inv ⊗≫ ε_ E E' ▷ X ⊗≫ 𝟙 X := by
  let k : (E' ⊗ X) ⊗ E ⟶ X :=
    𝟙 _ ⊗≫ E' ◁ (e.β X).inv ⊗≫ ε_ E E' ▷ X ⊗≫ 𝟙 X
  have h : dualHom (E' := E') e X = tensorRightHomEquiv (E' ⊗ X) E E' X k := by
    dsimp [dualHom, tensorRightHomEquiv, k]
    monoidal
  calc
    _ = (tensorRightHomEquiv (E' ⊗ X) E E' X).symm (dualHom (E' := E') e X) := by
      dsimp [tensorRightHomEquiv]
      monoidal
    _ = k := by rw [h, Equiv.symm_apply_apply]

private theorem dualHom_natural {E E' X Y : C} [ExactPairing E E']
    (e : HalfBraiding E) (f : X ⟶ Y) :
    E' ◁ f ≫ dualHom (E' := E') e Y = dualHom (E' := E') e X ≫ f ▷ E' := by
  calc
    E' ◁ f ≫ dualHom (E' := E') e Y = 𝟙 (E' ⊗ X) ⊗≫ (((E' ◁ f) ▷ 𝟙_ C) ≫ (E' ⊗ Y) ◁ η_ E E') ⊗≫
          E' ◁ (e.β Y).inv ▷ E' ⊗≫ ε_ E E' ▷ (Y ⊗ E') ⊗≫ 𝟙 (Y ⊗ E') := by
      unfold dualHom
      monoidal
    _ = 𝟙 (E' ⊗ X) ⊗≫ (E' ⊗ X) ◁ η_ E E' ⊗≫
          E' ◁ (f ▷ E ≫ (e.β Y).inv) ▷ E' ⊗≫ ε_ E E' ▷ (Y ⊗ E') ⊗≫ 𝟙 (Y ⊗ E') := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 (E' ⊗ X) ⊗≫ (E' ⊗ X) ◁ η_ E E' ⊗≫ E' ◁ (e.β X).inv ▷ E' ⊗≫
          ((E' ⊗ E) ◁ (f ▷ E') ≫ ε_ E E' ▷ (Y ⊗ E')) ⊗≫ 𝟙 (Y ⊗ E') := by
      rw [inv_natural]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      unfold dualHom
      monoidal

private theorem dualHom_tensor {E E' : C} [ExactPairing E E'] (e : HalfBraiding E) (X Y : C) :
    dualHom (E' := E') e (X ⊗ Y) =
      𝟙 _ ⊗≫ dualHom (E' := E') e X ▷ Y ⊗≫ X ◁ dualHom (E' := E') e Y ⊗≫ 𝟙 _ := by
  apply (tensorLeftHomEquiv (X ⊗ Y) E E' ((X ⊗ Y) ⊗ E')).injective
  have h := dualHom_cup (E' := E') e (X ⊗ Y)
  rw [inv_tensor] at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · dsimp [tensorLeftHomEquiv]
    monoidal
  symm
  calc
    _ = (𝟙 X ⊗≫ η_ E E' ▷ X ⊗≫ E ◁ dualHom (E' := E') e X) ▷ Y ⊗≫
          (E ⊗ X) ◁ dualHom (E' := E') e Y ⊗≫ 𝟙 _ := by
      dsimp [tensorLeftHomEquiv]
      monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ E E') ▷ Y ⊗≫
          ((e.β X).inv ▷ (E' ⊗ Y) ≫ (E ⊗ X) ◁ dualHom (E' := E') e Y) ⊗≫ 𝟙 _ := by
      rw [dualHom_cup (E' := E') e X]
      monoidal
    _ = X ◁ (𝟙 Y ⊗≫ η_ E E' ▷ Y ⊗≫ E ◁ dualHom (E' := E') e Y) ⊗≫
          (e.β X).inv ▷ (Y ⊗ E') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by rw [dualHom_cup (E' := E') e Y]; monoidal

private theorem inv_eq_cross_dual {E X X' : C} [ExactPairing X' X]
    (e : HalfBraiding E) :
    (e.β X).inv =
      𝟙 _ ⊗≫ (X ⊗ E) ◁ η_ X' X ⊗≫ X ◁ (e.β X').hom ▷ X ⊗≫
        ε_ X' X ▷ (E ⊗ X) ⊗≫ 𝟙 _ := by
  have h := e.naturality (η_ X' X)
  rw [e.monoidal, hom_unit] at h
  have hc : 𝟙 E ⊗≫ E ◁ η_ X' X ⊗≫ (e.β X').hom ▷ X ⊗≫ 𝟙 (X' ⊗ (E ⊗ X)) =
      𝟙 E ⊗≫ η_ X' X ▷ E ⊗≫ X' ◁ (e.β X).inv := by
    symm
    calc
      _ = 𝟙 E ⊗≫ ((E ◁ η_ X' X) ≫
            ((α_ E X' X).inv ≫ (e.β X').hom ▷ X ≫ (α_ X' E X).hom ≫
              X' ◁ (e.β X).hom ≫ (α_ X' X E).inv)) ⊗≫
            X' ◁ (e.β X).inv := by rw [h]; monoidal
      _ = (𝟙 E ⊗≫ E ◁ η_ X' X ⊗≫ (e.β X').hom ▷ X ⊗≫ 𝟙 (X' ⊗ (E ⊗ X))) ≫
            X' ◁ ((e.β X).hom ≫ (e.β X).inv) := by
        rw [whiskerLeft_comp]
        monoidal
      _ = _ := by simp
  symm
  calc
    _ = X ◁ (𝟙 E ⊗≫ E ◁ η_ X' X ⊗≫ (e.β X').hom ▷ X ⊗≫ 𝟙 (X' ⊗ (E ⊗ X))) ⊗≫
          ε_ X' X ▷ (E ⊗ X) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η_ X' X ▷ E ⊗≫
          ((X ⊗ X') ◁ (e.β X).inv ≫ ε_ X' X ▷ (E ⊗ X)) ⊗≫ 𝟙 _ := by
      rw [hc]
      monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ X' X ⊗≫ ε_ X' X ▷ X) ▷ E ⊗≫ (e.β X).inv := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

private theorem dualHom_eq_transpose {E E' X X' : C} [ExactPairing E E'] [ExactPairing X' X]
    (e : HalfBraiding E) :
    dualHom (E' := E') e X = transpose (X ⊗ E') (E' ⊗ X) (e.β X').hom := by
  unfold dualHom
  rw [inv_eq_cross_dual (X' := X')]
  change _ = (ρ_ (E' ⊗ X)).inv ≫ (E' ⊗ X) ◁ η_ (E ⊗ X') (X ⊗ E') ≫
    (E' ⊗ X) ◁ (e.β X').hom ▷ (X ⊗ E') ≫ (α_ _ _ _).inv ≫
    ε_ (X' ⊗ E) (E' ⊗ X) ▷ (X ⊗ E') ≫ (λ_ (X ⊗ E')).hom
  rw [tensor_coevaluation_eq, tensor_evaluation_eq]
  monoidal

variable [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C]

private theorem transpose_unitary {A A' B B' : C} [ExactPairing A A'] [ExactPairing B B']
    [IsStandard A A'] [IsStandard B B'] (i : A ≅ B) (hi : i.IsUnitary) :
    transpose A' B' i.hom ≫ (transpose A' B' i.hom)† = 𝟙 B' ∧
      (transpose A' B' i.hom)† ≫ transpose A' B' i.hom = 𝟙 A' := by
  rw [dagger_transpose, hi.dagger_hom]
  let : HasRightDual A := ⟨A'⟩
  let : HasRightDual B := ⟨B'⟩
  change i.homᘁ ≫ i.invᘁ = 𝟙 B' ∧ i.invᘁ ≫ i.homᘁ = 𝟙 A'
  constructor
  · rw [← comp_rightAdjointMate, i.inv_hom_id, rightAdjointMate_id]
    rfl
  · rw [← comp_rightAdjointMate, i.hom_inv_id, rightAdjointMate_id]
    rfl

private def dualIso {E E' : C} [ExactPairing E E'] [IsStandard E E']
    (e : HalfBraiding E) (he : e.IsUnitary) (X : C) : E' ⊗ X ≅ X ⊗ E' := by
  have h : dualHom (E' := E') e X ≫ (dualHom (E' := E') e X)† = 𝟙 _ ∧
      (dualHom (E' := E') e X)† ≫ dualHom (E' := E') e X = 𝟙 _ := by
    obtain ⟨X', p, hp⟩ := hasStandardDuals (C := C) X
    let : ExactPairing X' X := daggerSwap X X'
    let : IsStandard X' X := isStandard_daggerSwap X X'
    rw [dualHom_eq_transpose (X' := X')]
    exact transpose_unitary _ (he X')
  exact ⟨dualHom e X, (dualHom e X)†, h.1, h.2⟩

/-- A standard dual of an object with a unitary half-braiding carries a unitary half-braiding
for which the original coevaluation and evaluation lift to the unitary centre.
`module: dual-half-braiding.dual` -/
theorem exists_dual :
    ∀ {E E' : C} (e : HalfBraiding E) (he : e.IsUnitary) [ExactPairing E E'] [IsStandard E E'],
      ∃ (e' : HalfBraiding E') (he' : e'.IsUnitary),
        (∀ X : C, (e'.β X).hom = 𝟙 _ ⊗≫ (E' ⊗ X) ◁ η_ E E' ⊗≫ E' ◁ (e.β X).inv ▷ E' ⊗≫
          ε_ E E' ▷ (X ⊗ E') ⊗≫ 𝟙 _) ∧
        ∃ P : ExactPairing (⟨⟨E, e⟩, he⟩ : (Center.isUnitary C).FullSubcategory) ⟨⟨E', e'⟩, he'⟩,
          P.coevaluation.hom.f = η_ E E' ∧ P.evaluation.hom.f = ε_ E E' := by
  intro E E' e he p hp
  let e' : HalfBraiding E' :=
    { β := dualIso e he
      monoidal := fun X Y ↦ by
        change dualHom (E' := E') e (X ⊗ Y) = _
        rw [dualHom_tensor]
        change _ = (α_ E' X Y).inv ≫ dualHom (E' := E') e X ▷ Y ≫
          (α_ X E' Y).hom ≫ X ◁ dualHom (E' := E') e Y ≫ (α_ X Y E').inv
        monoidal
      naturality := dualHom_natural e }
  have he' : e'.IsUnitary := fun _ ↦ rfl
  refine ⟨e', he', fun _ ↦ rfl, ?_⟩
  let z : (Center.isUnitary C).FullSubcategory := ⟨⟨E, e⟩, he⟩
  let z' : (Center.isUnitary C).FullSubcategory := ⟨⟨E', e'⟩, he'⟩
  let cup : 𝟙_ (Center.isUnitary C).FullSubcategory ⟶ z ⊗ z' :=
    ObjectProperty.homMk ⟨η_ E E', fun X ↦ by
      change η_ E E' ▷ X ≫ ((α_ E E' X).hom ≫ E ◁ dualHom (E' := E') e X ≫
          (α_ E X E').inv ≫ (e.β X).hom ▷ E' ≫ (α_ X E E').hom) =
        ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ η_ E E'
      calc
        _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫ (𝟙 X ⊗≫ η_ E E' ▷ X ⊗≫ E ◁ dualHom (E' := E') e X) ⊗≫
              (e.β X).hom ▷ E' ⊗≫ 𝟙 (X ⊗ (E ⊗ E')) := by monoidal
        _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫ X ◁ η_ E E' ⊗≫ ((e.β X).inv ≫ (e.β X).hom) ▷ E' ⊗≫
              𝟙 (X ⊗ (E ⊗ E')) := by
          rw [dualHom_cup (E' := E')]
          monoidal
        _ = _ := by simp only [Iso.inv_hom_id]; monoidal⟩
  let cap : z' ⊗ z ⟶ 𝟙_ (Center.isUnitary C).FullSubcategory :=
    ObjectProperty.homMk ⟨ε_ E E', fun X ↦ by
      change ε_ E E' ▷ X ≫ ((λ_ X).hom ≫ (ρ_ X).inv) =
        ((α_ E' E X).hom ≫ E' ◁ (e.β X).hom ≫ (α_ E' X E).inv ≫
          dualHom (E' := E') e X ▷ E ≫ (α_ X E' E).hom) ≫ X ◁ ε_ E E'
      symm
      calc
        _ = 𝟙 ((E' ⊗ E) ⊗ X) ⊗≫ E' ◁ (e.β X).hom ⊗≫
              (𝟙 ((E' ⊗ X) ⊗ E) ⊗≫ dualHom (E' := E') e X ▷ E ⊗≫
                X ◁ ε_ E E' ⊗≫ 𝟙 X) ⊗≫ 𝟙 (X ⊗ 𝟙_ C) := by monoidal
        _ = 𝟙 ((E' ⊗ E) ⊗ X) ⊗≫ E' ◁ ((e.β X).hom ≫ (e.β X).inv) ⊗≫
              ε_ E E' ▷ X ⊗≫ 𝟙 (X ⊗ 𝟙_ C) := by
          rw [dualHom_cap (E' := E')]
          monoidal
        _ = _ := by simp only [Iso.hom_inv_id]; monoidal⟩
  let P : ExactPairing z z' :=
    { coevaluation' := cup
      evaluation' := cap
      coevaluation_evaluation' := by
        apply ObjectProperty.hom_ext
        apply Center.ext
        change (z'.obj ◁ cup.hom ≫ (α_ z'.obj z.obj z'.obj).inv ≫ cap.hom ▷ z'.obj).f =
          ((ρ_ z'.obj).hom ≫ (λ_ z'.obj).inv).f
        simp only [Center.comp_f, Center.whiskerLeft_f, Center.whiskerRight_f,
          Center.associator_inv_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f]
        exact coevaluation_evaluation E E'
      evaluation_coevaluation' := by
        apply ObjectProperty.hom_ext
        apply Center.ext
        change (cup.hom ▷ z.obj ≫ (α_ z.obj z'.obj z.obj).hom ≫ z.obj ◁ cap.hom).f =
          ((λ_ z.obj).hom ≫ (ρ_ z.obj).inv).f
        simp only [Center.comp_f, Center.whiskerLeft_f, Center.whiskerRight_f,
          Center.associator_hom_f, Center.leftUnitor_hom_f, Center.rightUnitor_inv_f]
        exact evaluation_coevaluation E E' }
  exact ⟨P, rfl, rfl⟩

end CategoryTheory.HalfBraiding
