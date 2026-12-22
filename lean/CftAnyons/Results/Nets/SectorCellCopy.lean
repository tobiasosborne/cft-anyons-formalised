/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetIntertwiner
public import CftAnyons.Defs.PastedRepresentation
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Results.Nets.ReferenceSectorCopy

/-! # A sector of the net is a charge in one cell of a given vacuum copy

Module `sector-cell-copy`. A sector is localised in the core of a cell off infinity, and a unitary
in the slot of this cell implements it in the pasted representation. So the copy of the sector is a
given copy of the vacuum with this unitary in one slot, after a unitary that is trivial off the core
of the cell, also on the arcs through infinity. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : CircleNet H}

/-- **A sector in one cell.** Let infinity lie off the closure of cell `i` enlarged by the middles
at its two ends, and let `S` be an intertwiner from the vacuum to a pasted representation. Let the
family `π` be unitarily equivalent to the vacuum on each proper arc. Then `Place_i(u) S V`
intertwines `π` with the pasted representation, for a unitary `u` and a unitary `V` that trivialises
`π` on every proper arc that does not meet the core of the cell.
`module: sector-cell-copy.exists` -/
theorem CircleNet.IsPasted.exists_cell_sector_isometry {n : ℕ} [NeZero n] {x r : Fin n → ℝ}
    {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π₀ : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hadd : A.IsStronglyAdditive) (hinner : A.IsInnerContinuous) (hHD : A.IsHaagDual)
    (hn : 2 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    (h : A.IsPasted x r W π₀) (i : Fin n)
    (hi : OnePoint.infty ∉ circleTurnPoint '' Icc (x i - r i) (nextCut x i + r (i + 1)))
    {S : H →L[ℂ] HilbertTensorPow H n} (hS : A.IsVacuumIntertwiner π₀ S)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalFamily univ π)
    (hloc : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ)) :
    ∃ (u : unitary (H →L[ℂ] H)) (V : K ≃ₗᵢ[ℂ] H),
      (∀ I : ProperArc, (∀ t, x i + r i < t → t < nextCut x i - r (i + 1) → circleTurnPoint t ∉ I) →
        ∀ a ∈ A.algebras I, ∀ ξ, V (π I a ξ) = a (V ξ)) ∧
      A.IsNetIntertwiner π π₀ (HilbertTensorPow.place i (u : H →L[ℂ] H) ∘L S ∘L
        (V.toContinuousLinearEquiv : K →L[ℂ] H)) := by
  obtain ⟨u, V, hV, hT⟩ :=
    h.exists_core_sector_intertwiner hadd hinner hHD hn hx hW i hi hS hπ hloc
  refine ⟨u, V, fun I hI ↦ hV I (disjoint_right.2 ?_), hT⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hI t ht.1 ht.2

/-- The trivial net and its vacuum representation satisfy the hypotheses on the net and the family.
The cut data are those of any pasted representation of the trivial net. -/
example {n : ℕ} [NeZero n] (hn : 2 ≤ n) {x r : Fin n → ℝ} (hx : IsCircleCuts x r)
    (W : Fin n → ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ) {π₀} (h : trivialCircleNet.IsPasted x r W π₀) (i : Fin n)
    (hi : OnePoint.infty ∉ circleTurnPoint '' Icc (x i - r i) (nextCut x i + r (i + 1)))
    {S : ℂ →L[ℂ] HilbertTensorPow ℂ n} (hS : trivialCircleNet.IsVacuumIntertwiner π₀ S) :
    ∃ (u : unitary (ℂ →L[ℂ] ℂ)) (V : ℂ ≃ₗᵢ[ℂ] ℂ),
      trivialCircleNet.IsNetIntertwiner (fun _ a ↦ a) π₀ (HilbertTensorPow.place i
        (u : ℂ →L[ℂ] ℂ) ∘L S ∘L (V.toContinuousLinearEquiv : ℂ →L[ℂ] ℂ)) :=
  have ⟨u, V, _, hT⟩ := h.exists_cell_sector_isometry trivialCircleNet_isStronglyAdditive
    trivialCircleNet_isInnerContinuous trivialCircleNet_isHaagDual hn hx
    (fun _ ↦ trivialCircleNet_isTwoCopyTransition _ _ _ _ _) i hi hS
    (CircleNet.isLocallyNormalFamily_id trivialCircleNet univ) fun _ ↦ ⟨.refl ℂ ℂ, fun _ _ _ ↦ rfl⟩
  ⟨u, V, hT⟩

end CftAnyons
