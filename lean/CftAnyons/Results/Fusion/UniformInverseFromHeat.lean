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
import CftAnyons.Results.Fusion.UniformInverseMobiusNet
import CftAnyons.Results.Nets.SplitFromTraceClass

/-!
# The common vacuum theorem without the hypotheses of Haag duality and the split property

Haag duality on the circle is proved by `LocalMobiusNet.isHaagDual`, and the split property follows
from trace-class heat by `LocalMobiusNet.hasSplitProperty_of_heat`.
-/

@[expose] public section

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

namespace CategoryTheory.Center

/-- **The common vacuum theorem for chiral conformal nets with trace-class heat.** The hypotheses on
the net are a unique vacuum, diffeomorphism covariance, strong additivity, finite index for one pair
of arcs and trace-class heat of the rotations. `module: uniform-inverse-from-heat.main` -/
theorem uniformInverse_of_heat
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H), A.HasUniqueVacuum → A.IsDiffeomorphismCovariant →
        A.toCircleNet.IsStronglyAdditive → A.toCircleNet.HasFiniteIndexPair →
        HasTraceClassRotationHeat A.U →
        ∃ X : H →L[ℂ] H,
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
          HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
            (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X := by
  obtain ⟨D', P, hP, hc, hA⟩ := uniformInverse_mobiusNet.{v, u, w} u
  exact ⟨D', P, hP, hc, fun A hv hd ha hi hh ↦
    hA A hv hd ⟨ha, A.hasSplitProperty_of_heat hv hh, hi⟩ hh⟩

end CategoryTheory.Center
