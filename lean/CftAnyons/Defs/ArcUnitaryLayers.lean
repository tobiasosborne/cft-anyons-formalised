/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CyclicArc
public import CftAnyons.Defs.NaturalFamily

/-! # Layers of unitary natural families on runs of groups of sites -/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

namespace CategoryTheory.Center

/-- Layers of unitary natural families on runs of groups of `s` sites on a ring of `m` groups: at
most `depth` layers, disjoint runs inside a layer, at most `width` groups per run. An entry is
(first group, number of groups, family). `db: arc-unitary-layers` -/
def ArcUnitaryLayers {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (m s : ℕ) {M : ℕ} [NeZero m]
    [NeZero M] (depth width : ℕ)
    (layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C Y M))) : Prop :=
  layers.length ≤ depth ∧
  (∀ E ∈ layers, E.Pairwise (fun g g' ↦
    Disjoint (cyclicArc m g.2.1 g.1) (cyclicArc m g'.2.1 g'.1))) ∧
  ∀ E ∈ layers, ∀ g ∈ E, g.2.1 ≤ width ∧ g.2.2 ∈ unitary (naturalFamilyAlgebra C Y M) ∧
    ∃ h : s * g.2.1 + (M - s * g.2.1) = M,
      g.2.2 ∈ arcSubalgebra Y Y' h ((s * g.1.val : ℕ) : ZMod M)

end CategoryTheory.Center
