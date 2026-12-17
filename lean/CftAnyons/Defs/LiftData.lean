/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FusionRing

/-!
# Lift data over a fusion ring

Lift data record the multiplicities of simple labels in the images of central simples. A site
specifies how many copies of each central simple to use.
-/

@[expose] public section

namespace CftAnyons.FusionRing

universe v

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R]

/-- Central simple labels and their underlying multiplicities in a fusion ring. The central unit
maps to the ring unit, and every central simple has nonempty underlying support. `db: lift-data` -/
structure LiftData (F : FusionRing ι R) where
  /-- The type of central simple labels. -/
  κ : Type v
  /-- The finite enumeration of central simple labels. -/
  [fintype : Fintype κ]
  /-- Equality of central simple labels is decidable. -/
  [decEq : DecidableEq κ]
  /-- The central unit label. -/
  one : κ
  /-- The multiplicity of each simple label in the image of a central simple. -/
  mult : κ → ι → ℕ
  mult_one : ∀ a, mult one a = if a = F.unit then 1 else 0
  exists_pos : ∀ σ, ∃ a, 0 < mult σ a

attribute [instance] LiftData.fintype LiftData.decEq

namespace LiftData

variable {F : FusionRing ι R} (L : LiftData.{v} F)

/-- The underlying fusion ring element of a site with multiplicities `n`.
`db: lift-data-under` -/
noncomputable def under (n : L.κ → ℕ) : R := ∑ σ, ∑ a, (n σ * L.mult σ a) • F.basis a

/-- A site is admissible when it has a central unit copy and its underlying support generates.
`db: admissible-site` -/
def Admissible (n : L.κ → ℕ) : Prop :=
  1 ≤ n L.one ∧ F.Generates (F.supp (L.under n))

end LiftData

end CftAnyons.FusionRing
