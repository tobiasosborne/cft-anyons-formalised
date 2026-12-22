/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.RingRotation
public import CftAnyons.Defs.RingSpace
public import CftAnyons.Defs.StageAlgebra

/-!
# The rotation of the ring in the stage algebra

A unitary of the stage algebra is the stage rotation if every puncture block of it is the rotation
of the ring by one site.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- A unitary of the stage algebra is the rotation of the ring of `M` sites by one site if its block
at every puncture is the ring rotation. There is exactly one, `stage-rotation.exists`.
`db: stage-rotation` -/
def IsStageRotation (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ)
    (ρ : unitary (StageAlgebra C Y M)) : Prop :=
  ∀ p : Puncture C, block ((stageEquiv Y M (ρ : StageAlgebra C Y M) : naturalFamilyAlgebra C Y M) :
      PunctureSum C Y M →L[ℂ] PunctureSum C Y M) p p =
    ringOp p.dual (ringRotation p.obj.obj Y Y' M).toLinearMap

end CategoryTheory.Center
