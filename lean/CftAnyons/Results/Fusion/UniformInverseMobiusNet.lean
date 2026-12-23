/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChiralCylinderNet
public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.LatticeClauses
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RotationWeightSpace
import CftAnyons.Results.Fusion.ConformalNetHypotheses
import CftAnyons.Results.Nets.MobiusNetHaagDuality

/-!
# The common vacuum theorem without the hypothesis of Haag duality

`uniformInverse_conformalNet` and `uniformInverse_conformalNet_of_hasFiniteIndexPair` with Haag
duality on the circle proved by `LocalMobiusNet.isHaagDual`.
-/

@[expose] public section

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

namespace CategoryTheory.Center

/-- **The common vacuum theorem for completely rational chiral conformal nets.** As
`uniformInverse_conformalNet`, without the hypothesis of Haag duality.
`module: uniform-inverse-mobius-net.main` -/
theorem uniformInverse_mobiusNet
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H), A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
        A.IsCompletelyRational → HasTraceClassRotationHeat A.U →
        ∃ X : H →L[ℂ] H,
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
          HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
            (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X := by
  obtain ⟨D', P, hP, hc, hA⟩ := uniformInverse_conformalNet.{v, u, w} u
  exact ⟨D', P, hP, hc, fun A h₁ h₂ h₃ h₄ ↦ hA A h₁ h₂ h₃ h₄ A.isHaagDual⟩

/-- **The common vacuum theorem for chiral conformal nets of finite index.** As
`uniformInverse_conformalNet_of_hasFiniteIndexPair`, without the hypothesis of Haag duality. The two
hypotheses on all local conformal nets `B` on the space `H` that remain, the split property and
strong additivity, are theorems of the literature. They are not proved here.
`module: uniform-inverse-mobius-net.finite_index` -/
theorem uniformInverse_mobiusNet_of_hasFiniteIndexPair
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        (∀ B : LocalMobiusNet H, B.HasUniqueVacuum → B.IsDiffeomorphismCovariant →
          B.toCircleNet.HasSplitProperty) →
        (∀ B : LocalMobiusNet H, B.HasUniqueVacuum → B.IsDiffeomorphismCovariant →
          B.toCircleNet.HasSplitProperty → B.toCircleNet.HasFiniteIndexPair →
            B.toCircleNet.IsStronglyAdditive) →
        ∀ A : LocalMobiusNet H, A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
          A.toCircleNet.HasFiniteIndexPair → HasTraceClassRotationHeat A.U →
          ∃ X : H →L[ℂ] H,
            (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X ξ = (Real.exp (-n) : ℂ) • ξ) ∧
            (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
            HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
              (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X := by
  obtain ⟨D', P, hP, hc, hA⟩ := uniformInverse_conformalNet_of_hasFiniteIndexPair.{v, u, w} u
  exact ⟨D', P, hP, hc, hA fun B _ _ ↦ B.isHaagDual⟩

end CategoryTheory.Center
