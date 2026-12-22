/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NaturalFamily

/-! # The neutral ring space and postcomposition on ring spaces -/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing
open scoped CategoryTheory.DaggerCategory

namespace CategoryTheory.Center

/-- The ring Hilbert space of `M` cells `Y` around the unit puncture.
`db: neutral-ring` -/
abbrev NeutralRing (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) (M : ℕ) : Type v :=
  RingSpace (Puncture.unit (C := C)).obj.obj Puncture.unit.dual Y M

/-- Postcomposition with `F : Y^N ⟶ Y^M`, as a bounded map between ring spaces of one puncture.
`db: ring-postcomposition` -/
def ringPostcomp {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (a' : C) [ExactPairing z.1 a'] {Y : C} {N M : ℕ}
    (F : tensorPow Y N ⟶ tensorPow Y M) : RingSpace z a' Y N →L[ℂ] RingSpace z a' Y M :=
  LinearMap.toContinuousLinearMap (E := RingSpace z a' Y N) (F' := RingSpace z a' Y M)
    (Linear.rightComp ℂ z.1 F)

end CategoryTheory.Center
