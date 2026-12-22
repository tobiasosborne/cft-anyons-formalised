/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleCuts
public import CftAnyons.Defs.LocallyNormalFamily
public import CftAnyons.Defs.TensorPairPlace

/-! # The pasted representation of a net along circle cuts

The circle is cut at the points `x i`, and the net acts on one copy of its Hilbert space for each
cell. The core of cell `i` acts in slot `i`. The middle of cut `i` acts in the two slots `i - 1`
and `i` next to the cut, through a unitary `W i` onto two copies. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `π` represents the net on one copy per cell: the core of cell `i` acts in slot `i`, the middle
of cut `i` through `W i` in the slots `i - 1` and `i`. `db: pasted-representation` -/
structure CircleNet.IsPasted (A : CircleNet H) {n : ℕ} [NeZero n] (x r : Fin n → ℝ)
    (W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H)
    (π : ProperArc → (H →L[ℂ] H) →
      (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)) : Prop where
  /-- The maps form a locally normal family on all proper arcs. -/
  family : A.IsLocallyNormalFamily univ π
  /-- An arc in the core of cell `i` acts in slot `i`. -/
  core : ∀ (i : Fin n) (I : ProperArc),
    (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i + r i) (nextCut x i - r (i + 1)) →
      ∀ a ∈ A.algebras I, π I a = place i a
  /-- An arc in the middle of cut `i` acts through `W i` in the slots `i - 1` and `i`. -/
  middle : ∀ (i : Fin n) (h : i - 1 ≠ i) (I : ProperArc),
    (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - r i) (x i + r i) →
      ∀ a ∈ A.algebras I, π I a = placePair (i - 1) i h ((W i).conjStarAlgEquiv a)

/-- The trivial net has a pasted representation for all cuts, radii and unitaries, since every
operator on `ℂ` is a scalar and all placements agree on scalars. -/
example {n : ℕ} [NeZero n] (x r : Fin n → ℝ) (W : Fin n → ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ) :
    trivialCircleNet.IsPasted x r W fun _ ↦ place 0 := by
  have hs (a : ℂ →L[ℂ] ℂ) : a = algebraMap ℂ (ℂ →L[ℂ] ℂ) (a 1) := by
    ext
    simp [Algebra.algebraMap_eq_smul_one]
  refine ⟨((CircleNet.isLocallyNormalRep_id trivialCircleNet univ).starAlgHom_comp (place 0)
    (isNormalOn_place 0)).isLocallyNormalFamily, fun i _ _ a _ ↦ ?_, fun i h _ _ a _ ↦ ?_⟩
  · rw [hs a, AlgHomClass.commutes, AlgHomClass.commutes]
  · rw [hs a, AlgHomClass.commutes, AlgHomClass.commutes, AlgHomClass.commutes]

end CftAnyons
