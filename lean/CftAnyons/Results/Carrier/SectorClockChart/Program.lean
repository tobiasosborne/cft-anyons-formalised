/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SectorClockChart.Pieces
public import CftAnyons.Results.Carrier.SectorClockChart.ProgramEdges

/-!
# The program on the path words

Module `sector-clock-chart`. The program is zero on every path word except the last branch word, and
there it is the operator of the trial on the data in their order on the ring.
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

/-- The program vanishes on the path words without a final head. -/
theorem sectorProgram_eq_zero (h : 2 ≤ n * R) (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (q : Q) (j : Fin (n * R))
    (u : ClockStep (n * R)) (hu : ∀ k : Fin (n * R - 1), (k : ℕ) + 2 = n * R → u ≠ .branch k) :
    sectorProgram z a' X X' v h K (clockPathWord q j u) = 0 := by
  sorry

open Classical in
/-- The program on the last branch word, in coordinates that turn the sparse words to their order on
the ring. The words `ω b` are read from the mark. -/
theorem sectorProgram_final (hn : 2 ≤ n) (hR : 2 ≤ R) [Nonempty V] (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (q : Q)
    (hK : ∀ x ∈ sparsePrefixSpace n R V (n * R), K q x ∈ sparsePrefixSpace n R V (n * R)) (j : Fin (n * R))
    (k : Fin (n * R - 1)) (hk : (k : ℕ) + 2 = n * R)
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hA : ∀ y ∈ sparsePrefixSpace n R V (n * R), A y = (wordShift (n * R) (Option V) ^ (j : ℕ)) y)
    (hA' : ∀ y, A y ∈ sparsePrefixSpace n R V (n * R) ↔ y ∈ sparsePrefixSpace n R V (n * R))
    (ω : (Fin (n * R) → Option V) → (T.mark q ⟶ tensorPow X (n * R)))
    (hω : ∀ (t : Fin (n * R)) (b : Fin (n * R) → Option V),
      EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) → ∀ m : z.1 ⟶ T.mark q,
      arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) ((n * R - 1 : ℕ) : ℤ)
          (sectorProgramGate v h K t) (m ≫ ω b) =
        ∑ b' : Fin (n * R) → Option V,
          if EuclideanSpace.single b' (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) then
            (((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
              ⟪(wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ)) (EuclideanSpace.single b' 1),
                K q ((wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
                  (EuclideanSpace.single b 1))⟫_ℂ) •
              (m ≫ ω b')
          else 0)
    (Θ : wordSector z a' X v (clockPathWord q j (.branch k)) →ₗᵢ[ℂ]
      HomSpace z.1 a' (T.mark q) ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hrange : ∀ x, Θ x ∈ ((sparsePrefixSpace n R V (n * R)).subtype.lTensor (HomSpace z.1 a' (T.mark q))).range)
    (hΘ : ∀ b : Fin (n * R) → Option V, EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) →
      ∀ m : z.1 ⟶ T.mark q, ∃ x : wordSector z a' X v (clockPathWord q j (.branch k)),
        (x : RingSpace z a' X (n * R)) =
          (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω b) ∧
        Θ x = (m : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1))
    (x : wordSector z a' X v (clockPathWord q j (.branch k))) :
    Θ (sectorProgram z a' X X' v h K _ x) =
      ((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) •
        (K q).toLinearMap.lTensor (HomSpace z.1 a' (T.mark q)) (Θ x) := by
  sorry

end CategoryTheory.Center
