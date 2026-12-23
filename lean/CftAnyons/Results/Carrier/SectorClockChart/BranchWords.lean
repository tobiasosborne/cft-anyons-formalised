/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SectorClockChart.Coordinates
public import CftAnyons.Results.Carrier.SectorClockChart.Pieces
public import CftAnyons.Results.Carrier.SectorClockChart.ProgramEdges

/-!
# The branch words read from the mark

Module `sector-clock-chart`. The words of the collecting branch, with the coordinates of their
sectors, the two collecting moves and the program on the final head.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory TensorProduct InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
  (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
  [ExactPairing X X'] [IsStandard X X']
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)

include hz hv

open Classical in
/-- The branch words, read from the mark. The word `ω k b` has the first `k + 2` data of `b` in the
collecting head and the others in their cells. -/
theorem exists_branchWords [NeZero (n * R)] (h : 2 ≤ n * R) (q : Q) :
    ∃ ω : Fin (n * R - 1) → (Fin (n * R) → Option V) → (T.mark q ⟶ tensorPow X (n * R)),
      -- coordinates of the branch words
      (∀ (j : Fin (n * R)) (k : Fin (n * R - 1))
        (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (Fin (n * R) → Option V)),
        (∀ y, A y ∈ sparsePrefixSpace n R V (k + 2) ↔ y ∈ sparsePrefixSpace n R V (k + 2)) →
        ∃ Θ : wordSector z a' X v (clockPathWord q j (.branch k)) ≃ₗᵢ[ℂ]
            ((sparsePrefixSpace n R V (k + 2)).subtype.lTensor (HomSpace z.1 a' (T.mark q))).range,
          ∀ b : Fin (n * R) → Option V,
            EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (k + 2) → ∀ m : z.1 ⟶ T.mark q,
            ∃ x : wordSector z a' X v (clockPathWord q j (.branch k)),
              (x : RingSpace z a' X (n * R)) =
                (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω k b) ∧
              (Θ x : HomSpace z.1 a' (T.mark q) ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V)) =
                (m : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1)) ∧
      -- the first collecting move, back to the idle word
      (∀ k : Fin (n * R - 1), k.val = 0 → ∀ b : Fin (n * R) → Option V,
        EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (k + 2) → ∀ m : z.1 ⟶ T.mark q,
        arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) 0 (moveGate v (.collect q h))†
            (m ≫ ω k b) = m ≫
          markWord (v ⟨.B0 q, ⟨fun _ ↦ b 0, trivial⟩⟩) id (n * R) 0
        fun i ↦ v ⟨.R, ⟨fun _ ↦ b i, trivial⟩⟩) ∧
      -- the other collecting moves
      (∀ (k k' : Fin (n * R - 1)) (hk : k'.val = k.val + 1) (b : Fin (n * R) → Option V),
        EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (k' + 2) → ∀ m : z.1 ⟶ T.mark q,
        arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) ((k + 1 : ℕ) : ℤ)
            (moveGate v (.extend q (k + 1) (by omega) (by omega)))† (m ≫ ω k' b) = m ≫ ω k b) ∧
      -- the program on the final head
      ∀ (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
          EuclideanSpace ℂ (Fin (n * R) → Option V)) (k : Fin (n * R - 1)), k.val + 2 = n * R →
        ∀ (t : Fin (n * R)) (b : Fin (n * R) → Option V),
        EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) → ∀ m : z.1 ⟶ T.mark q,
        arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) ((n * R - 1 : ℕ) : ℤ)
            (sectorProgramGate v h K t) (m ≫ ω k b) =
          ∑ b' : Fin (n * R) → Option V,
            if EuclideanSpace.single b' (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) then
            (((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
              ⟪(wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ)) (EuclideanSpace.single b' 1),
                K q ((wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
                  (EuclideanSpace.single b 1))⟫_ℂ) •
              (m ≫ ω k b')
            else 0 := by
  sorry

end CategoryTheory.Center
