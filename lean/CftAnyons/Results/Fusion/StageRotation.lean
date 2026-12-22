/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BendMap
public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.FusionCategory
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.RingRotation
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.StageRotation
public import CftAnyons.Defs.TensorPower
import CftAnyons.Results.Fusion.LatticeAnnulus
import CftAnyons.Results.Fusion.StageAlgebra

/-!
# The rotation of the ring by one site

The ring rotation is natural in the object of the centre at the puncture. So the rotations at all
punctures together are one unitary of the stage algebra.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap
open scoped DaggerCategory

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

private theorem bend_source {z₁ z₂ : Center C} (h : z₁ ⟶ z₂) (Y Y' V : C)
    [ExactPairing Y Y'] (f : z₂.1 ⟶ Y ⊗ V) :
    bend ℂ z₁ Y Y' V (h.f ≫ f) = h.f ≫ bend ℂ z₂ Y Y' V f := by
  calc
    _ = 𝟙 z₁.1 ⊗≫ z₁.1 ◁ (ε_ Y Y')† ⊗≫
        ((z₁.2.β Y').hom ≫ Y' ◁ h.f ≫ bendLeft Y' f) ▷ Y := by
      rw [← bendLeft_comp]
      rfl
    _ = 𝟙 z₁.1 ⊗≫ (z₁.1 ◁ (ε_ Y Y')† ≫ h.f ▷ (Y' ⊗ Y)) ⊗≫
        ((z₂.2.β Y').hom ≫ bendLeft Y' f) ▷ Y := by
      rw [← h.comm_assoc]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      change _ = h.f ≫ (𝟙 z₂.1 ⊗≫ z₂.1 ◁ (ε_ Y Y')† ⊗≫
        ((z₂.2.β Y').hom ≫ bendLeft Y' f) ▷ Y)
      monoidal

private theorem ringRotation_symm_source {z₁ z₂ : Center C} (h : z₁ ⟶ z₂) (Y Y' : C)
    [ExactPairing Y Y'] (M : ℕ) (f : z₂.1 ⟶ tensorPow Y M) :
    (ringRotation z₁ Y Y' M).symm (h.f ≫ f) = h.f ≫ (ringRotation z₂ Y Y' M).symm f := by
  cases M with
  | zero => rfl
  | succ m =>
    rw [ringRotation_succ_symm_apply, ringRotation_succ_symm_apply]
    exact (congrArg (· ≫ _) (bend_source h Y Y' (tensorPow Y m) f)).trans (Category.assoc ..)

/-- The ring rotation commutes with precomposition by a morphism of the centre.
`module: stage-rotation.natural` -/
theorem ringRotation_source {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {z₁ z₂ : Center C} (h : z₁ ⟶ z₂) (Y Y' : C)
    [ExactPairing Y Y'] (M : ℕ) (f : z₂.1 ⟶ tensorPow Y M) :
    ringRotation z₁ Y Y' M (h.f ≫ f) = h.f ≫ ringRotation z₂ Y Y' M f := by
  apply (ringRotation z₁ Y Y' M).symm.injective
  rw [LinearEquiv.symm_apply_apply, ringRotation_symm_source, LinearEquiv.symm_apply_apply]

/-- Two elements of the stage algebra with the same block at every puncture are equal. -/
private theorem stage_ext {Y : C} {M : ℕ} {S S' : StageAlgebra C Y M}
    (h : ∀ p : Puncture C,
      block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p =
        block ((stageEquiv Y M S' : naturalFamilyAlgebra C Y M) :
          PunctureSum C Y M →L[ℂ] _) p p) : S = S' := by
  refine (stageEquiv Y M).injective (Subtype.ext (lp.ext_operatorBlock fun p q ↦ ?_))
  by_cases hpq : p = q
  · subst hpq
    exact h p
  · exact ((stageEquiv Y M S).2.1.1 p q hpq).trans ((stageEquiv Y M S').2.1.1 p q hpq).symm

/-- The rotation of the ring by one site is an element of the stage algebra, and the only
one that is the ring rotation at every puncture. `module: stage-rotation.exists` -/
theorem exists_stageRotation {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) :
    ∃! ρ : unitary (StageAlgebra C Y M), IsStageRotation Y Y' M ρ := by
  let B (p : Puncture C) : RingSpace p.obj.obj p.dual Y M →L[ℂ] RingSpace p.obj.obj p.dual Y M :=
    ringOp p.dual (ringRotation p.obj.obj Y Y' M).toLinearMap
  have hB (p) : B p ∈ unitary _ :=
    ringOp_ringRotation_mem_unitary p.obj.obj p.obj.property p.dual Y Y' M
  have hB1 (p) : ‖B p‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self (B p)).2 (hB p).1 x, one_mul]
  let A : PunctureSum C Y M →L[ℂ] PunctureSum C Y M := lp.diagonal B zero_le_one hB1
  have hs (p) : block A p p = B p := lp.operatorBlock_diagonal_same B zero_le_one hB1 p
  have hne (p q) (h : p ≠ q) : block A p q = 0 := lp.operatorBlock_diagonal_ne B zero_le_one hB1 h
  have hstar (p q) (h : p ≠ q) : block (star A) p q = 0 := by
    rw [block_star, hne q p h.symm]; exact map_zero _
  have hnat (p q : Puncture C) (φ : p.obj ⟶ q.obj) (f : q.obj.obj.1 ⟶ tensorPow Y M) :
      B p (φ.hom.f ≫ f) = (φ.hom.f ≫ (B q f : q.obj.obj.1 ⟶ tensorPow Y M) :
        RingSpace p.obj.obj p.dual Y M) := ringRotation_source φ.hom Y Y' M f
  have hA : A ∈ naturalFamilyAlgebra C Y M := by
    refine ⟨⟨hne, fun p q φ f ↦ ?_⟩, hstar, fun p q φ f ↦ ?_⟩
    · rw [hs, hs]
      exact hnat p q φ f
    · rw [block_star, block_star, hs, hs]
      let g : RingSpace q.obj.obj q.dual Y M := (B q).adjoint f
      have h1 : B q g = f := DFunLike.congr_fun (hB q).2 f
      have h2 : B p (φ.hom.f ≫ g) = φ.hom.f ≫ f :=
        (hnat p q φ g).trans (congrArg (φ.hom.f ≫ ·) h1)
      exact (congrArg (B p).adjoint h2.symm).trans (DFunLike.congr_fun (hB p).1 _)
  let S : StageAlgebra C Y M := (stageEquiv Y M).symm ⟨A, hA⟩
  have hS : stageEquiv Y M S = ⟨A, hA⟩ := (stageEquiv Y M).apply_symm_apply _
  have hSu : S ∈ unitary (StageAlgebra C Y M) := by
    rw [Unitary.mem_iff]
    constructor
    · refine stage_ext fun p ↦ ?_
      rw [map_mul, map_star, map_one, hS]
      change block (star A * A) p p = block 1 p p
      rw [block_mul _ _ _ _ hne, block_star, hs, block_one]
      exact (hB p).1
    · refine stage_ext fun p ↦ ?_
      rw [map_mul, map_star, map_one, hS]
      change block (A * star A) p p = block 1 p p
      rw [block_mul _ _ _ _ hstar, block_star, hs, block_one]
      exact (hB p).2
  refine ⟨⟨S, hSu⟩, fun p ↦ ?_, fun ρ hρ ↦ Subtype.ext (stage_ext fun p ↦ ?_)⟩
  · change block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p =
    _
    rw [hS]; exact hs p
  · rw [hρ p]
    change _ =
      block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p
    rw [hS]; exact (hs p).symm

end CategoryTheory.Center
