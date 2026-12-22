/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.DualPower
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.StageAlgebra

/-!
# The clock Hamiltonian on the ring of sites

An element of the stage algebra is the site Hamiltonian if every puncture block of it is the clock
Hamiltonian on the ring of blocks, carried over by the regrouping.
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

/-- `S` is the Hamiltonian of L41 on the ring of `M = n R m` sites: at every puncture it is the
clock Hamiltonian of the ring of `n R` blocks of `m` sites with the program of `K`, after the
regrouping. `db: site-hamiltonian` -/
def IsSiteHamiltonian (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M : ℕ} [NeZero n]
    (hR : 0 < R) (h : 2 ≤ n * R) (e : n * R * m = M)
    (b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)) (K : SpinWords n d →L[ℂ] SpinWords n d)
    (S : StageAlgebra C Y M) : Prop :=
  letI := tensorPowExactPairing Y Y' m
  ∀ p : Puncture C,
    block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p ∘L
      siteRegroup p.obj.obj p.dual Y m (n * R) e =
    siteRegroup p.obj.obj p.dual Y m (n * R) e ∘L
      clockHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) b h (programOnData hR K)

end CategoryTheory.Center
