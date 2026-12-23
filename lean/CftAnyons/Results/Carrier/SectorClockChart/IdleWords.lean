/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockOperator
public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Results.Carrier.OneMarkRotation
public import CftAnyons.Results.Carrier.SectorClockChart.Arcs
public import CftAnyons.Results.Carrier.SectorClockChart.Pieces

/-!
# The idle words and the hop

Module `sector-clock-chart`. The idle word read from the mark and turned to its cell is the word
with the data in their order on the ring. The hop moves the mark to the next cell, and across the
seam it gives the inverse of the inverse twist.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory TensorProduct InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
  [Fintype Q] [DecidableEq Q]
  (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
  [ExactPairing X X'] [IsStandard X X']
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)

omit [DecidableEq V] [Fintype Q] [DecidableEq Q] [Fintype V] in
include hz in
/-- The idle word with the data in their order on the ring. -/
theorem ringRotation_pow_idleWord [NeZero (n * R)] (q : Q) (j : Fin (n * R))
    (d : Fin (n * R) → Option V) (f : z.1 ⟶ T.mark q) :
    (ringRotation z X X' (n * R) ^ (j : ℕ)) (f ≫
      markWord (v ⟨.B0 q, ⟨fun _ ↦ d ((finRotate (n * R) ^ (j : ℕ)) 0), trivial⟩⟩) id (n * R) 0
        fun i ↦ v ⟨.R, ⟨fun _ ↦ d ((finRotate (n * R) ^ (j : ℕ)) i), trivial⟩⟩) =
      f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ d j, trivial⟩⟩)
        (fun i ↦ v ⟨.R, ⟨fun _ ↦ d i, trivial⟩⟩) (n * R) j id := by
  sorry

include hz hv in
/-- The hop of the idle words in coordinates in which the sparse words are the words on the ring. -/
theorem sectorHop_idle (h : 2 ≤ n * R) (q : Q)
    (Θ : ∀ j : Fin (n * R), wordSector z a' X v (clockPathWord q j .idle) ≃ₗᵢ[ℂ]
      HomSpace z.1 a' (T.mark q) ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hΘ : ∀ (j : Fin (n * R)) (f : z.1 ⟶ T.mark q) (d : Fin (n * R) → Option V),
      EuclideanSpace.single d (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) →
      ((Θ j).symm ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] EuclideanSpace.single d (1 : ℂ)) :
        RingSpace z a' X (n * R)) = f ≫
      markWord (v ⟨.B0 q, ⟨fun _ ↦ d j, trivial⟩⟩)
        (fun i ↦ v ⟨.R, ⟨fun _ ↦ d i, trivial⟩⟩) (n * R) j id)
    (e : HopEdge Q (n * R)) (j : Fin (n * R)) (he : e.src = clockPathWord q j .idle)
    (f : z.1 ⟶ T.mark q) (τ : ℂ) (hτ : τ ≠ 0) (hf : inverseTwist z a' ≫ f = τ • f)
    (x : EuclideanSpace ℂ (Fin (n * R) → Option V)) (hx : x ∈ sparsePrefixSpace n R V (n * R)) :
    (blockOp (F := fun w ↦ wordSector z a' X v w) e.src e.tgt (sectorHop z a' X X' v h e)
      (PiLp.single 2 (clockPathWord q j .idle)
        ((Θ j).symm ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] x))) :
        PiLp 2 fun w ↦ wordSector z a' X v w) (clockPathWord q (finRotate (n * R) j) .idle) =
      (Θ (finRotate (n * R) j)).symm ((if (j : ℕ) + 1 = n * R then τ⁻¹ else 1 : ℂ) •
        ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] x)) := by
  sorry

end CategoryTheory.Center
