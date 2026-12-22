/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NeutralRing
public import CftAnyons.Defs.PeriodicBank

/-! # Insertion of an isometric vacancy is an isometry of ring spaces -/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing
open scoped CategoryTheory.DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

private theorem eqToHom_comp_dagger {C : Type u} [Category.{v} C] [DaggerCategory C] {X X' : C}
    (h : X = X') : eqToHom h ≫ (eqToHom h)† = 𝟙 X := by
  subst h; simp

private theorem comp_isometry {C : Type u} [Category.{v} C] [DaggerCategory C] {X X' X'' : C}
    {f : X ⟶ X'} {f' : X' ⟶ X''} (h : f ≫ f† = 𝟙 _) (h' : f' ≫ f'† = 𝟙 _) :
    (f ≫ f') ≫ (f ≫ f')† = 𝟙 _ := by
  rw [DaggerCategory.dagger_comp, Category.assoc, reassoc_of% h', h]

private theorem insertAux_comp_dagger {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] [DaggerMonoidal C] (Y : C) (i : 𝟙_ C ⟶ Y) (hi : i ≫ i† = 𝟙 _)
    (u : List Bool) : insertAux Y i u ≫ (insertAux Y i u)† = 𝟙 _ := by
  induction u with
  | nil =>
    change 𝟙 (𝟙_ C) ≫ (𝟙 (𝟙_ C))† = 𝟙 _
    simp
  | cons b u ih =>
    have hw : (Y ◁ insertAux Y i u) ≫ (Y ◁ insertAux Y i u)† = 𝟙 _ := by
      rw [DaggerMonoidal.dagger_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, ih,
        MonoidalCategory.whiskerLeft_id]
    cases b with
    | true => exact comp_isometry (eqToHom_comp_dagger _) hw
    | false =>
      refine comp_isometry (eqToHom_comp_dagger _) (comp_isometry (by simp) (comp_isometry ?_ hw))
      rw [DaggerMonoidal.dagger_whiskerRight, ← MonoidalCategory.comp_whiskerRight, hi,
        MonoidalCategory.id_whiskerRight]

/-- Insertion of an isometric vacancy at the detail slots of a word is an isometry.
`module: insertion-isometry.insertion` -/
theorem detailInsertion_comp_dagger {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (i : 𝟙_ C ⟶ Y) (hi : i ≫ i† = 𝟙 _) (u : List Bool) {M N : ℕ}
    (hM : u.length = M) (hN : u.count true = N) :
    detailInsertion Y i u hM hN ≫ (detailInsertion Y i u hM hN)† = 𝟙 _ :=
  comp_isometry (eqToHom_comp_dagger _)
    (comp_isometry (insertAux_comp_dagger Y i hi u) (eqToHom_comp_dagger _))

/-- Postcomposition with an isometry is an isometry of ring spaces, for every solution of the
conjugate equations at the puncture. `module: insertion-isometry.postcomposition` -/
theorem ringPostcomp_isometry {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (a' : C) [ExactPairing z.1 a'] {Y : C} {N M : ℕ}
    {F : tensorPow Y N ⟶ tensorPow Y M} (hF : F ≫ F† = 𝟙 _) :
    (ringPostcomp z a' F).adjoint ∘L ringPostcomp z a' F = 1 := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  change ⟪y, (ringPostcomp z a' F).adjoint (ringPostcomp z a' F x)⟫_ℂ = ⟪y, x⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, ringSpace_inner, ringSpace_inner]
  have key (a b : z.1 ⟶ tensorPow Y N) : (b ≫ F) ≫ (a ≫ F)† = b ≫ a† := by
    rw [DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hF]
  exact congrArg (fun f ↦ unitScalar (trace z.1 a' f)) (key y x)

end CategoryTheory.Center
