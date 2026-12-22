/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.GroupCode
public import CftAnyons.Defs.MarkWave
public import CftAnyons.Defs.NeutralRing
public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.RingSpace
public import CftAnyons.Defs.TensorPower

/-!
# Regrouping of blocks to sites, and the code of the comparison maps

The clock of L41 lives on a ring of blocks of `m` sites, the stage algebras on the ring of sites.
The regrouping identifies the two ring spaces. The site code is the comparison map of the clock on
the ring of sites, written as a group code.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped BigOperators DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

open CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Regrouping of a ring of `N` blocks of `m` sites as a ring of `M = N * m` sites.
`db: site-regrouping` -/
def siteRegroup (z : Center C) (a' : C) [ExactPairing z.1 a'] (Y : C) (m N : ℕ) {M : ℕ}
    (h : N * m = M) :
    RingSpace z a' (tensorPow Y m) N →L[ℂ] RingSpace z a' Y M :=
  LinearMap.toContinuousLinearMap (E := RingSpace z a' (tensorPow Y m) N) (F' := RingSpace z a' Y M)
    (Linear.rightComp ℂ z.1 ((blockPowerIso Y m N).hom ≫ eqToHom (congrArg (tensorPow Y) h)))

/-- The comparison map on the ring of sites: the group code of the regrouped group copies with the
uniform mark wave. `db: site-code` -/
def siteCode {Y : C} {n R m d : ℕ} [NeZero n] (b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)) :
    SpinWords n d →L[ℂ] NeutralRing C Y (n * (R * m)) :=
  groupCode (fun p ↦ groupCopies b p ≫ (blockPowerIso Y m R).hom) (markWave n R)

end CategoryTheory.Center
