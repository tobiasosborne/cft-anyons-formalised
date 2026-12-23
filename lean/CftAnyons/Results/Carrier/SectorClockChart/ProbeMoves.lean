/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TrialTest
public import CftAnyons.Results.Carrier.SectorClockChart.Arcs
public import CftAnyons.Results.Carrier.SectorClockChart.Pieces

/-!
# The moves of the probe on the words read from the mark

Module `sector-clock-chart`. The gates of the three moves of the probe, applied to the words that
are read from the mark: the idle word, the sweep words and the finished word.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory TensorProduct InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
  (z : Center C) (X X' : C)
  [ExactPairing X X'] [IsStandard X X']
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)

include hv

/-- The emission carries the idle word to the first sweep word. -/
theorem arcOp_emit_idleWord [NeZero (n * R)] (hN : n * R - 1 + 1 = n * R) (h : 2 ≤ n * R) (q : Q)
    (y : Fin (n * R - 1)) (hy : y.val = 0) (b : Fin (n * R) → Option V) (m : z.1 ⟶ T.mark q) :
    arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) 0 (moveGate v (.emit q)) (m ≫
      markWord (v ⟨.B0 q, ⟨fun _ ↦ b 0, trivial⟩⟩) id (n * R) 0
        fun i ↦ v ⟨.R, ⟨fun _ ↦ b i, trivial⟩⟩) =
      (m ≫ T.after q) ≫
      pairWord (v ⟨.A q, ⟨fun _ ↦ b 0, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ b ⟨y + 1, by omega⟩, trivial⟩⟩)
        id (n * R - 1) y (fun i ↦ if i.val < y.val then v ⟨.L q, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩
          else v ⟨.R, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩) ≫
        eqToHom (congrArg (tensorPow X) hN) := by
  sorry

/-- A step of the probe carries a sweep word to the next one. -/
theorem arcOp_carry_sweepWord [NeZero (n * R)] (hN : n * R - 1 + 1 = n * R) (h : 2 ≤ n * R) (q : Q)
    (y y' : Fin (n * R - 1)) (hy : y'.val = y.val + 1) (b : Fin (n * R) → Option V)
    (m : z.1 ⟶ T.swept q ⊗ T.probe q) :
    arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) ((y + 1 : ℕ) : ℤ)
        (moveGate v (.carry q)) (m ≫
      pairWord (v ⟨.A q, ⟨fun _ ↦ b 0, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ b ⟨y + 1, by omega⟩, trivial⟩⟩)
        id (n * R - 1) y (fun i ↦ if i.val < y.val then v ⟨.L q, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩
          else v ⟨.R, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩) ≫
        eqToHom (congrArg (tensorPow X) hN)) = m ≫
      pairWord (v ⟨.A q, ⟨fun _ ↦ b 0, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ b ⟨y' + 1, by omega⟩, trivial⟩⟩)
        id (n * R - 1) y' (fun i ↦ if i.val < y'.val then v ⟨.L q, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩
          else v ⟨.R, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩) ≫
        eqToHom (congrArg (tensorPow X) hN) := by
  sorry

/-- The absorption carries the finished word to the last sweep word, across the seam. -/
theorem arcOp_absorb_doneWord [NeZero (n * R)] (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] (c' : Q → C) [∀ q, ExactPairing (T.probe q) (c' q)]
    [∀ q, IsStandard (T.probe q) (c' q)] (hN : n * R - 1 + 1 = n * R) (h : 2 ≤ n * R) (q : Q)
    (y : Fin (n * R - 1)) (hy : y.val + 2 = n * R) (b : Fin (n * R) → Option V) (m : z.1 ⟶ T.mark q) :
    arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) ((n * R - 1 : ℕ) : ℤ)
        (moveGate v (.absorb q)) (m ≫
      markWord (v ⟨.B1 q, ⟨fun _ ↦ b 0, trivial⟩⟩) id (n * R) 0
        fun i ↦ v ⟨.L q, ⟨fun _ ↦ b i, trivial⟩⟩) =
      T.back z c' q m ≫
      pairWord (v ⟨.A q, ⟨fun _ ↦ b 0, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ b ⟨y + 1, by omega⟩, trivial⟩⟩)
        id (n * R - 1) y (fun i ↦ if i.val < y.val then v ⟨.L q, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩
          else v ⟨.R, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩) ≫
        eqToHom (congrArg (tensorPow X) hN) := by
  sorry

end CategoryTheory.Center
