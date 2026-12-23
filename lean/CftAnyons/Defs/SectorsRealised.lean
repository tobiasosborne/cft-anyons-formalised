/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.SectorClauses
public import CftAnyons.Defs.SectorData

/-!
# Lattice realisation of a list of sectors with the vacuum

The clauses of the main theorem on finite lists of sectors, for the list with the vacuum added.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons

/-- The list `S` of sectors of the net `A`, with the vacuum added at the unit puncture, is lattice
realised at the punctures `ζ` on the site `Y` with the dual `Y'`: for every bound `ℓ < 1` on the
length of the arcs the lattice clauses hold for the list on `Option ι`. The entry `none` is the
vacuum representation on `H` itself, with the rotations `Rot`, the heat `X₀` and spin zero. The
model may depend on `ℓ`. The puncture `ζ s` is the source of the ring space `Hom(ζ s, Y ^ M)`;
under a braided identification of the sectors with the centre as in L68 it is the dual of the label
of `S s`, and nothing here fixes this. That the punctures match the spins is a hypothesis of the
theorem and not part of this definition. Nothing is said on fusion or braiding.
`db: sectors-realised` -/
def SectorsRealised {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C] (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : CircleNet H)
    (Rot : ℝ → unitary (H →L[ℂ] H)) (X₀ : H →L[ℂ] H) {ι : Type*} [Fintype ι] (S : ι → SectorData H)
    (ζ : ι → Puncture C) : Prop :=
  let S₀ : Option ι → SectorData H := .withVacuum Rot X₀ S
  ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 →
    HasSectorClauses Y Y' (fun o : Option ι ↦ o.elim Puncture.unit ζ) A Rot X₀ (fun o ↦ (S₀ o).π)
      (fun o ↦ (S₀ o).U) (fun o ↦ (S₀ o).X) (fun o ↦ (S₀ o).spin) ℓ

end CategoryTheory.Center
