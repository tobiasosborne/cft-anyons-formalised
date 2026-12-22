/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.RingClock

/-! # Spin operators on groups of blocks -/

@[expose] public section

universe v u

open scoped CategoryTheory.DaggerCategory InnerProductSpace
open CftAnyons CftAnyons.UnitChart

noncomputable section

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C]

open Classical in
/-- The endomorphism of `r` groups of `R` blocks that acts as `A` on the spin letters of the group
words, leaves their marks alone, and vanishes on the complement of the group words.
`db: spin-gate` -/
def spinGate {B : C} {n R d r : ℕ} (b : Letter n R (Fin d) → (𝟙_ C ⟶ B))
    (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :
    tensorPow B (r * R) ⟶ tensorPow B (r * R) :=
  (blockPowerIso B R r).inv ≫
    wordGate (groupCopies b) r (fun p q ↦
      if (fun i ↦ (p i).2) = (fun i ↦ (q i).2) then
        ⟪(EuclideanSpace.single (fun i ↦ (q i).1) 1 : EuclideanSpace ℂ (Fin r → Fin d)),
          A (EuclideanSpace.single (fun i ↦ (p i).1) 1)⟫_ℂ else 0) ≫
    (blockPowerIso B R r).hom

end CategoryTheory
