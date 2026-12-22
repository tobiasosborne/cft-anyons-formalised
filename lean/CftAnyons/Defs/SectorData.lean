/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CovariantSector

/-!
# Lists of sectors and the vacuum

A finite list of sectors of a net on `H` is a family `S : ι → SectorData H`, whose members carry their
own Hilbert spaces. That they are covariant sectors is the separate hypothesis
`SectorData.IsSectorOf`. The list with the vacuum added is a family on `Option ι`.
-/

@[expose] public section

namespace CftAnyons

universe w

/-- The data of a sector of a net on `H`, with its Hilbert space: a representation, rotations, a heat
and a spin. Nothing is asked of them here. The space lies in the universe of `H`, so that the vacuum
representation on `H` itself can stand in the same list. D3 of `briefs/l68.md`. `db: sector-data` -/
structure SectorData (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The space of the sector. -/
  K : Type w
  [normedAddCommGroup : NormedAddCommGroup K]
  [innerProductSpace : InnerProductSpace ℂ K]
  [completeSpace : CompleteSpace K]
  /-- The representation, one map for every proper arc. -/
  π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)
  /-- The rotations. -/
  U : ℝ → unitary (K →L[ℂ] K)
  /-- The heat. -/
  X : K →L[ℂ] K
  /-- The spin, whose exponential `e^{2πi spin}` is the full turn. -/
  spin : ℝ

namespace SectorData

attribute [instance] normedAddCommGroup innerProductSpace completeSpace

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The data `S` are an irreducible covariant sector of the net `A` with the rotations `Rot`.
`db: sector-of-net` -/
abbrev IsSectorOf (S : SectorData H) (A : CircleNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) : Prop :=
  A.IsCovariantSector Rot S.π S.U S.X S.spin

/-- The vacuum representation on `H` itself, with the rotations `Rot`, the heat `X₀` and spin zero.
`db: vacuum-sector-data` -/
abbrev vacuum (Rot : ℝ → unitary (H →L[ℂ] H)) (X₀ : H →L[ℂ] H) : SectorData H :=
  ⟨H, fun _ a ↦ a, Rot, X₀, 0⟩

/-- The list `S` with the vacuum added, as the entry `none`. `db: sectors-with-vacuum` -/
abbrev withVacuum {ι : Type*} (Rot : ℝ → unitary (H →L[ℂ] H)) (X₀ : H →L[ℂ] H)
    (S : ι → SectorData H) : Option ι → SectorData H :=
  fun o ↦ o.elim (vacuum Rot X₀) S

end SectorData

end CftAnyons
