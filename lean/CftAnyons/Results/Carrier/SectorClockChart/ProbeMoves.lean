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

omit [IsStandard X X'] in
/-- The emission carries the idle word to the first sweep word. -/
theorem arcOp_emit_idleWord [NeZero (n * R)] (hN : n * R - 1 + 1 = n * R) (h : 2 ≤ n * R) (q : Q)
    (y : Fin (n * R - 1)) (hy : y.val = 0) (b : Fin (n * R) → Option V) (m : z.1 ⟶ T.mark q) :
    arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) 0 (moveGate v (.emit q)) (m ≫
      markWord (v ⟨.B0 q, ⟨fun _ ↦ b 0, trivial⟩⟩) id (n * R) 0
        fun i ↦ v ⟨.R, ⟨fun _ ↦ b i, trivial⟩⟩) =
      (m ≫ T.after q) ≫
      pairWord (v ⟨.A q, ⟨fun _ ↦ b 0, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ b ⟨y + 1, by omega⟩, trivial⟩⟩)
        id (n * R - 1) y (fun i ↦ if i.val < y.val then
          v ⟨.L q, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩
          else v ⟨.R, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩) ≫
        eqToHom (congrArg (tensorPow X) hN) := by
  have e : (⟨y + 1, by omega⟩ : Fin (n * R)) = ⟨1, by omega⟩ := Fin.ext (by simp [hy])
  refine arcOp_markWord_emit z X X' hN (by omega) _ _ _ _ (T.after q) _ _ ?_ (fun i _ ↦ ?_) m y hy
  · exact (letterPair_comp_moveGate_emit hv q _ _).trans (congrArg (fun d ↦
      ((ρ_ (T.mark q)).hom ≫ T.after q) ≫ letterPair (v ⟨.A q, ⟨fun _ ↦ b 0, trivial⟩⟩)
        (v ⟨.H q, ⟨fun _ ↦ d, trivial⟩⟩)) (congrArg b e.symm))
  · exact ite_eq_right (by omega)

omit [IsStandard X X'] in
/-- A step of the probe carries a sweep word to the next one. -/
theorem arcOp_carry_sweepWord [NeZero (n * R)] (hN : n * R - 1 + 1 = n * R) (h : 2 ≤ n * R) (q : Q)
    (y y' : Fin (n * R - 1)) (hy : y'.val = y.val + 1) (b : Fin (n * R) → Option V)
    (m : z.1 ⟶ T.swept q ⊗ T.probe q) :
    arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) ((y + 1 : ℕ) : ℤ)
        (moveGate v (.carry q)) (m ≫
      pairWord (v ⟨.A q, ⟨fun _ ↦ b 0, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ b ⟨y + 1, by omega⟩, trivial⟩⟩)
        id (n * R - 1) y (fun i ↦ if i.val < y.val then
          v ⟨.L q, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩
          else v ⟨.R, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩) ≫
        eqToHom (congrArg (tensorPow X) hN)) = m ≫
      pairWord (v ⟨.A q, ⟨fun _ ↦ b 0, trivial⟩⟩)
        (v ⟨.H q, ⟨fun _ ↦ b ⟨y' + 1, by omega⟩, trivial⟩⟩)
        id (n * R - 1) y' (fun i ↦ if i.val < y'.val then
          v ⟨.L q, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩
          else v ⟨.R, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩) ≫
        eqToHom (congrArg (tensorPow X) hN) := by
  refine arcOp_pairWord_carry z X X' hN (by omega) _ _ _ _ y y' hy _ _ ?_ (fun i hi hi' ↦ ?_) m
  · refine (congrArg (fun t ↦ letterPair (v ⟨.H q, ⟨fun _ ↦ b ⟨y + 1, by omega⟩, trivial⟩⟩) t ≫
      moveGate v (.carry q)) (ite_eq_right (by omega))).trans ?_
    refine (letterPair_comp_moveGate_carry hv q _ _).trans (congrArg (fun t ↦
      ((ρ_ (T.probe q)).hom ≫ (λ_ (T.probe q)).inv) ≫
        letterPair t (v ⟨.H q, ⟨fun _ ↦ b ⟨y' + 1, by omega⟩, trivial⟩⟩)) ?_)
    exact (ite_eq_left (by omega)).symm
  · have h₁ : i.val ≠ y.val := fun e ↦ hi (Fin.ext e)
    have h₂ : i.val ≠ y'.val := fun e ↦ hi' (Fin.ext e)
    by_cases hlt : i.val < y.val
    · exact (ite_eq_left (by omega)).trans (ite_eq_left hlt).symm
    · exact (ite_eq_right (by omega)).trans (ite_eq_right hlt).symm

/-- The absorption carries the finished word to the last sweep word, across the seam. -/
theorem arcOp_absorb_doneWord [NeZero (n * R)] (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] (c' : Q → C) [∀ q, ExactPairing (T.probe q) (c' q)]
    [∀ q, IsStandard (T.probe q) (c' q)] (hN : n * R - 1 + 1 = n * R) (h : 2 ≤ n * R) (q : Q)
    (y : Fin (n * R - 1)) (hy : y.val + 2 = n * R) (b : Fin (n * R) → Option V)
    (m : z.1 ⟶ T.mark q) :
    arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) ((n * R - 1 : ℕ) : ℤ)
        (moveGate v (.absorb q)) (m ≫
      markWord (v ⟨.B1 q, ⟨fun _ ↦ b 0, trivial⟩⟩) id (n * R) 0
        fun i ↦ v ⟨.L q, ⟨fun _ ↦ b i, trivial⟩⟩) =
      T.back z c' q m ≫
      pairWord (v ⟨.A q, ⟨fun _ ↦ b 0, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ b ⟨y + 1, by omega⟩, trivial⟩⟩)
        id (n * R - 1) y (fun i ↦ if i.val < y.val then
          v ⟨.L q, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩
          else v ⟨.R, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩) ≫
        eqToHom (congrArg (tensorPow X) hN) := by
  have e : (⟨y + 1, by omega⟩ : Fin (n * R)) = ⟨n * R - 1, by omega⟩ :=
    Fin.ext (by simp only; omega)
  refine arcOp_markWord_absorb z X X' hz a' (c' q) hN (by omega) _ _ _ _ (T.before q) _ y hy _ ?_
    (fun i hi ↦ ?_) m
  · exact (letterPair_comp_moveGate_absorb hv q _ _).trans (congrArg (fun d ↦
      ((λ_ (T.mark q)).hom ≫ T.before q) ≫ letterPair (v ⟨.H q, ⟨fun _ ↦ d, trivial⟩⟩)
        (v ⟨.A q, ⟨fun _ ↦ b 0, trivial⟩⟩)) (congrArg b e.symm))
  · have h₁ : i.val ≠ y.val := fun e ↦ hi (Fin.ext e)
    exact ite_eq_left (by omega)

end CategoryTheory.Center
