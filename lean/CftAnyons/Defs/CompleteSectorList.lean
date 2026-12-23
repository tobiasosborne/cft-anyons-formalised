/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EquivalentNetRepresentations
public import CftAnyons.Defs.IrreducibleNetRepresentation
public import CftAnyons.Defs.SectorData

/-!
# Complete lists of sectors

A list of sectors of a net is complete if its members are irreducible representations of the net on
the circle, pairwise inequivalent, and every irreducible representation is equivalent to one of
them. The class of representations is that of `CircleNet.IsIrreducibleRep`.
-/

@[expose] public section

open ContinuousLinearMap Set

namespace CftAnyons

universe w

/-- The family `S` is a complete list of the irreducible locally normal representations of the net
on the circle, each once. Of the data only the spaces and the maps are used. The spaces run over the
universe of `H`, because the vacuum stands in the same list. `db: complete-sector-list` -/
structure CircleNet.IsCompleteSectorList {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : CircleNet H) {ι : Type*}
    (S : ι → SectorData H) : Prop where
  /-- The members are irreducible representations. `db: complete-sector-list` -/
  rep : ∀ i, A.IsIrreducibleRep (S i).π
  /-- Two members are not equivalent. `db: complete-sector-list` -/
  inequivalent : ∀ i k, A.AreEquivalent (S i).π (S k).π → i = k
  /-- Every irreducible representation is equivalent to a member. `db: complete-sector-list` -/
  complete : ∀ {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)), A.IsIrreducibleRep π →
      ∃ i, A.AreEquivalent π (S i).π

/-- Every irreducible representation is equivalent to exactly one member of a complete list.
`db: complete-sector-list` -/
theorem CircleNet.IsCompleteSectorList.existsUnique {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} {ι : Type*} {S : ι → SectorData H}
    (h : A.IsCompleteSectorList S) {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsIrreducibleRep π) :
    ∃! i, A.AreEquivalent π (S i).π := by
  obtain ⟨i, hi⟩ := h.complete π hπ
  exact ⟨i, hi, fun k hk ↦ h.inequivalent k i (hk.symm.trans hi)⟩

end CftAnyons
