/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NeutralRing
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.StageComparison

/-!
# The observable tower of stage algebras

A stage tower of neutral rings carries the tower of the stage algebras. Each algebra acts by its
projection to the unit puncture, and injective connecting maps that intertwine these actions with
the isometries of the tower are given.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped BigOperators DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The observable tower of the stage algebras: `StageAlgebra C Y (M k)` acts on the neutral ring
of `M k` sites by the stage projection, and the maps `α k` are given. `db: stage-observables` -/
abbrev stageObservables {Y : C} {M : ℕ → ℕ} (S : StageTower (fun k ↦ NeutralRing C Y (M k)) H)
    (α : ∀ k, StageAlgebra C Y (M k) →⋆ₐ[ℂ] StageAlgebra C Y (M (k + 1)))
    (hα : ∀ k, Function.Injective (α k))
    (hV : ∀ k a, stageProjection Y (M (k + 1)) (α k a) ∘L (S.V k).toContinuousLinearMap =
      (S.V k).toContinuousLinearMap ∘L stageProjection Y (M k) a) : S.Observables where
  𝔄 k := StageAlgebra C Y (M k)
  α := α
  injective_α := hα
  π k := stageProjection Y (M k)
  π_α_comp_V := hV

end CategoryTheory.Center
