/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockSelector
public import CftAnyons.Results.Carrier.SectorClockChart.Pieces

/-!
# Rows in coordinates

Module `sector-clock-chart`. If the gate of a move carries the words of one sector, read from the
mark, to those of another one, then the row of the move edge is a difference in the coordinates.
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

include hz hv

/-- The row of a move of the probe in coordinates. The words `ω b` and `ω' b` are read from the mark
at the cell `j`, and the gate of the move acts between them by `ι` on the charge. -/
theorem norm_moveRow_probe (h : 2 ≤ n * R) (δ : ℝ) (e : MoveEdge Q (n * R)) (q : Q) (j : Fin (n * R))
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    {w w' : Fin (n * R) → ClockLetter Q (n * R)} (hs : e.src = w) (ht : e.tgt = w')
    (μ : ClockMove Q (n * R)) (hμ : e.kind = μ) (r : ℕ)
    (hr : ((e.1.2.1 - j : Fin (n * R)) : ℕ) = r)
    (hq : μ = .emit q ∨ μ = .carry q ∨ μ = .absorb q) {O O' : C}
    (ω : (Fin (n * R) → Option V) → (O ⟶ tensorPow X (n * R)))
    (ω' : (Fin (n * R) → Option V) → (O' ⟶ tensorPow X (n * R)))
    (Θ : wordSector z a' X v w ≃ₗᵢ[ℂ]
      HomSpace z.1 a' O ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (Θ' : wordSector z a' X v w' ≃ₗᵢ[ℂ]
      HomSpace z.1 a' O' ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hΘ : ∀ (b : Fin (n * R) → Option V) (m : z.1 ⟶ O),
      (Θ.symm ((m : HomSpace z.1 a' O) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1)) :
        RingSpace z a' X (n * R)) = (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω b))
    (hΘ' : ∀ (b : Fin (n * R) → Option V) (m : z.1 ⟶ O'),
      (Θ'.symm ((m : HomSpace z.1 a' O') ⊗ₜ[ℂ] A (EuclideanSpace.single b 1)) :
        RingSpace z a' X (n * R)) = (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω' b))
    (ι : HomSpace z.1 a' O →ₗᵢ[ℂ] HomSpace z.1 a' O')
    (hmove : ∀ (b : Fin (n * R) → Option V) (m : z.1 ⟶ O),
      arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (r : ℤ) (moveGate v μ) (m ≫ ω b) =
        (show z.1 ⟶ O' from ι m) ≫ ω' b)
    (x : PiLp 2 fun w ↦ wordSector z a' X v w) :
    ‖moveRow (F := fun w ↦ wordSector z a' X v w) δ (rowSource z a' X X' v h)
      (rowTarget z a' X X' v h) e x‖ =
      ‖Θ' (x w') - (e.weight δ : ℂ) •
        ι.rTensor (EuclideanSpace ℂ (Fin (n * R) → Option V)) (Θ (x w))‖ := by
  sorry

/-- The row of a collecting move in coordinates. The data of the target are the words in the space
`Y`, and the adjoint of the gate of the move carries the words of the target to those of the
source. -/
theorem norm_moveRow_collect (h : 2 ≤ n * R) (δ : ℝ) (e : MoveEdge Q (n * R)) (q : Q) (j : Fin (n * R))
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    {w w' : Fin (n * R) → ClockLetter Q (n * R)} (hs : e.src = w) (ht : e.tgt = w')
    (μ : ClockMove Q (n * R)) (hμ : e.kind = μ) (r : ℕ)
    (hr : ((e.1.2.1 - j : Fin (n * R)) : ℕ) = r)
    (hq : (∃ hn, μ = .collect q hn) ∨ ∃ i hi hn, μ = .extend q i hi hn) {O : C}
    (ω ω' : (Fin (n * R) → Option V) → (O ⟶ tensorPow X (n * R)))
    (Y : Submodule ℂ (EuclideanSpace ℂ (Fin (n * R) → Option V)))
    (hY : Y ≤ Submodule.span ℂ {y | y ∈ Y ∧ ∃ b, y = EuclideanSpace.single b (1 : ℂ)})
    (hA : ∀ y, A y ∈ Y ↔ y ∈ Y)
    (Θ : wordSector z a' X v w →ₗᵢ[ℂ]
      HomSpace z.1 a' O ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (Θ' : wordSector z a' X v w' →ₗᵢ[ℂ]
      HomSpace z.1 a' O ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hrange : ∀ x, Θ' x ∈ (Y.subtype.lTensor (HomSpace z.1 a' O)).range)
    (hΘ : ∀ b : Fin (n * R) → Option V, EuclideanSpace.single b (1 : ℂ) ∈ Y →
      ∀ m : z.1 ⟶ O, ∃ x : wordSector z a' X v w, (x : RingSpace z a' X (n * R)) =
        (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω b) ∧
        Θ x = (m : HomSpace z.1 a' O) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1))
    (hΘ' : ∀ b : Fin (n * R) → Option V, EuclideanSpace.single b (1 : ℂ) ∈ Y →
      ∀ m : z.1 ⟶ O, ∃ x : wordSector z a' X v w', (x : RingSpace z a' X (n * R)) =
        (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω' b) ∧
        Θ' x = (m : HomSpace z.1 a' O) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1))
    (hmove : ∀ b : Fin (n * R) → Option V, EuclideanSpace.single b (1 : ℂ) ∈ Y →
      ∀ m : z.1 ⟶ O, arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (r : ℤ) (moveGate v μ)†
        (m ≫ ω' b) = m ≫ ω b)
    (x : PiLp 2 fun w ↦ wordSector z a' X v w) :
    ‖moveRow (F := fun w ↦ wordSector z a' X v w) δ (rowSource z a' X X' v h)
      (rowTarget z a' X X' v h) e x‖ =
      ‖Θ' (x w') - (e.weight δ : ℂ) • Θ (x w)‖ := by
  sorry

end CategoryTheory.Center
