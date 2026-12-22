/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SectorClockMoves
public import CftAnyons.Results.Carrier.UnitChart

/-!
# Gates, arcs and edges for the path chart of a charged mark

Module `sector-clock-chart`, the self-contained steps. The gates of the clock moves, the hop gate
and the program gate act on letters by one term or by the matrix of the program. An operator on an
arc replaces the letters of the arc. A word on the ring and an operator on an arc are turned by the
rotation of the ring. The cyclic shift of the sparse code is extended to all data. The edges between
the path words are of the five kinds, at the cell of the moving letter.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory InnerProductSpace

section Gates

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}

/-- The gate of the emission on a pair of letters. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_moveGate_emit (hv : IsObjectCopies v) (q : Q) (d d' : Option V) :
    letterPair (v ⟨.B0 q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.R, ⟨fun _ ↦ d', trivial⟩⟩) ≫
        moveGate v (.emit q) =
      ((ρ_ (T.mark q)).hom ≫ T.after q) ≫
        letterPair (v ⟨.A q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ d', trivial⟩⟩) := by
  sorry

/-- The gate of a step of the probe on a pair of letters. The head leaves its datum behind and takes
the next one. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_moveGate_carry (hv : IsObjectCopies v) (q : Q) (d d' : Option V) :
    letterPair (v ⟨.H q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.R, ⟨fun _ ↦ d', trivial⟩⟩) ≫
        moveGate v (.carry q) =
      ((ρ_ (T.probe q)).hom ≫ (λ_ (T.probe q)).inv) ≫
        letterPair (v ⟨.L q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ d', trivial⟩⟩) := by
  sorry

/-- The gate of the absorption on a pair of letters. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_moveGate_absorb (hv : IsObjectCopies v) (q : Q) (d d' : Option V) :
    letterPair (v ⟨.L q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.B1 q, ⟨fun _ ↦ d', trivial⟩⟩) ≫
        moveGate v (.absorb q) =
      ((λ_ (T.mark q)).hom ≫ T.before q) ≫
        letterPair (v ⟨.H q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.A q, ⟨fun _ ↦ d', trivial⟩⟩) := by
  sorry

/-- The adjoint of the gate that starts to collect, on a pair of letters. The two data of the head
go back to the mark and to the unit letter. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_dagger_moveGate_collect (hv : IsObjectCopies v) (q : Q) (hn : 2 ≤ n * R)
    (g : Fin 2 → Option V)
    (hg : ∃ (s : Fin R) (u : Fin n → V), ∀ t, g t = sparseWord s u (Fin.castLE hn t)) :
    (letterPair (v ⟨.P q, ⟨Fin.elim0, trivial⟩⟩) (v ⟨.G q 1 le_rfl hn, ⟨g, hg⟩⟩) ≫
        (moveGate v (.collect q hn))† : T.mark q ⊗ 𝟙_ C ⟶ tensorPow X 2) =
      letterPair (v ⟨.B0 q, ⟨fun _ ↦ g 0, trivial⟩⟩) (v ⟨.R, ⟨fun _ ↦ g 1, trivial⟩⟩) := by
  sorry

/-- The adjoint of the gate that moves the collecting head, on a pair of letters. The last datum of
the head goes back to the unit letter. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_dagger_moveGate_extend (hv : IsObjectCopies v) (q : Q) (i : ℕ) (hi : 1 ≤ i)
    (hn : i + 2 ≤ n * R) (g : Fin (i + 1 + 1) → Option V)
    (hg : ∃ (s : Fin R) (u : Fin n → V), ∀ t, g t = sparseWord s u (Fin.castLE hn t))
    (hg' : ∃ (s : Fin R) (u : Fin n → V), ∀ t : Fin (i + 1), g t.castSucc =
      sparseWord s u (Fin.castLE (by omega) t)) :
    (letterPair (v ⟨.D q i hi hn, ⟨Fin.elim0, trivial⟩⟩)
        (v ⟨.G q (i + 1) (by omega) hn, ⟨g, hg⟩⟩) ≫
          (moveGate v (.extend q i hi hn))† : 𝟙_ C ⊗ 𝟙_ C ⟶ tensorPow X 2) =
      letterPair (v ⟨.G q i hi (by omega), ⟨fun t ↦ g t.castSucc, hg'⟩⟩)
        (v ⟨.R, ⟨fun _ ↦ g (Fin.last _), trivial⟩⟩) := by
  sorry

/-- The hop gate on a pair of letters. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_hopGate (hv : IsObjectCopies v) (q : Q) (d d' : Option V) :
    letterPair (v ⟨.B0 q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.R, ⟨fun _ ↦ d', trivial⟩⟩) ≫ hopGate v q =
      ((ρ_ (T.mark q)).hom ≫ (λ_ (T.mark q)).inv) ≫
        letterPair (v ⟨.R, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.B0 q, ⟨fun _ ↦ d', trivial⟩⟩) := by
  sorry

/-- The program gate on a final head, whose index is `n * R - 1`: the matrix of the operator of the
trial between the stored data, turned to their order on the ring.
`module: sector-clock-chart.chart` -/
theorem letter_comp_sectorProgramGate [Fintype Q] [DecidableEq V] (hv : IsObjectCopies v)
    (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) (q : Q) (i : ℕ) (hi : 1 ≤ i)
    (hi' : i + 1 ≤ n * R) (hN : i + 1 = n * R) (x : Payload n R V (.G () i hi hi')) :
    (v ⟨.G q i hi hi', x⟩ : 𝟙_ C ⟶ X) ≫ (ρ_ X).inv ≫ sectorProgramGate v h K t =
      ∑ y : Payload n R V (.G () i hi hi'),
        (((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
          ⟪(wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
              (EuclideanSpace.single (fun a ↦ y.1 (Fin.cast hN.symm a)) 1),
            K q ((wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
              (EuclideanSpace.single (fun a ↦ x.1 (Fin.cast hN.symm a)) 1))⟫_ℂ) •
          ((v ⟨.G q i hi hi', y⟩ : 𝟙_ C ⟶ X) ≫ (ρ_ X).inv) := by
  sorry

/-- The program gate vanishes on every letter that is not a final head.
`module: sector-clock-chart.chart` -/
theorem letter_comp_sectorProgramGate_eq_zero [Fintype Q] [DecidableEq V] (hv : IsObjectCopies v)
    (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) (l : SectorLetter Q n R V)
    (hl : ∀ q i hi hi', i + 1 = n * R → l.1 ≠ .G q i hi hi') :
    v l ≫ (ρ_ X).inv ≫ sectorProgramGate v h K t = 0 := by
  sorry

end Gates

namespace Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C] (z : Center C) (X X' : C) [ExactPairing X X']

section Arc

/-- One step of the moving letter, which may change on the way.
`module: sector-clock-chart.chart` -/
theorem arcOp_comp_pairWord_step {A c : C} {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) {M : ℕ} (β : A ⟶ X)
    (γ γ' : c ⟶ X) (T : tensorPow X 2 ⟶ tensorPow X 2) (r l : ι)
    (hT : (ρ_ c).inv ≫ letterPair γ (v r) ≫ T = (λ_ c).inv ≫ letterPair (v l) γ')
    (h : 2 + M = M + 2) (u : z.1 ⟶ A ⊗ c) (y : Fin M) (w : Fin (M + 1) → ι) (hw : w y.succ = r) :
    arcOp z X X' h (y + 1 : ℕ) T (u ≫ pairWord β γ v (M + 1) y.castSucc w) =
      u ≫ pairWord β γ' v (M + 1) y.succ (Function.update w y.castSucc l) := by
  sorry

/-- An operator on two neighbouring unit letters behind the mark in the cell `0`.
`module: sector-clock-chart.chart` -/
theorem arcOp_comp_markWord_unitPair {b : C} (c : b ⟶ X) {n N : ℕ} [NeZero N] (h : 2 + n = N)
    (T : tensorPow X 2 ⟶ tensorPow X 2) (i : ℕ) (hi : 1 ≤ i) (hi' : i + 1 < N)
    (w w' : Fin N → (𝟙_ C ⟶ X)) (hw : ∀ r : Fin N, (r : ℕ) ≠ i → (r : ℕ) ≠ i + 1 → w' r = w r)
    (hT : letterPair (w ⟨i, by omega⟩) (w ⟨i + 1, hi'⟩) ≫ T =
      letterPair (w' ⟨i, by omega⟩) (w' ⟨i + 1, hi'⟩)) (f : z.1 ⟶ b) :
    arcOp z X X' h (i : ℤ) T (f ≫ markWord c id N 0 w) = f ≫ markWord c id N 0 w' := by
  sorry

/-- An operator on one unit letter behind the mark in the cell `0`.
`module: sector-clock-chart.chart` -/
theorem arcOp_comp_markWord_unitCell {b : C} (c : b ⟶ X) {n N : ℕ} [NeZero N] (h : 1 + n = N)
    (T : tensorPow X 1 ⟶ tensorPow X 1) {ι : Type*} [Fintype ι] (t : ι → ℂ) (i : ℕ) (hi : 1 ≤ i)
    (hi' : i < N) (w : Fin N → (𝟙_ C ⟶ X)) (w' : ι → Fin N → (𝟙_ C ⟶ X))
    (hw : ∀ η, ∀ r : Fin N, (r : ℕ) ≠ i → w' η r = w r)
    (hT : w ⟨i, hi'⟩ ≫ (ρ_ X).inv ≫ T = ∑ η, t η • (w' η ⟨i, hi'⟩ ≫ (ρ_ X).inv)) (f : z.1 ⟶ b) :
    arcOp z X X' h (i : ℤ) T (f ≫ markWord c id N 0 w) =
      ∑ η, t η • (f ≫ markWord c id N 0 (w' η)) := by
  sorry

variable [IsStandard X X']

/-- An operator on one cell that vanishes on the letter there vanishes on the word.
`module: sector-clock-chart.chart` -/
theorem arcOp_comp_objectWord_eq_zero (hz : z.2.IsUnitary) {n N : ℕ} (h : 1 + n = N)
    (T : tensorPow X 1 ⟶ tensorPow X 1) (t : Fin N) {A : Fin N → C} (v : ∀ i, A i ⟶ X)
    (hT : v t ≫ (ρ_ X).inv ≫ T = 0) (f : z.1 ⟶ wordObj N A) :
    arcOp z X X' h (t : ℕ) T (f ≫ objectWord N v) = 0 := by
  sorry

/-- The states of a word on the ring are the turned states of the word whose letters are turned
back. `module: sector-clock-chart.chart` -/
theorem exists_eq_comp_objectWord_iff_turn (hz : z.2.IsUnitary) {N : ℕ} (j : ℕ) {A : Fin N → C}
    (v : ∀ i, A i ⟶ X) (ψ : z.1 ⟶ tensorPow X N) :
    (∃ f : z.1 ⟶ wordObj N A, ψ = f ≫ objectWord N v) ↔
      ∃ f : z.1 ⟶ wordObj N fun i ↦ A ((finRotate N ^ j) i),
        ψ = (ringRotation z X X' N ^ j) (f ≫ objectWord N fun i ↦ v ((finRotate N ^ j) i)) := by
  sorry

/-- An operator on the arc from the cell `i` on, applied to a state turned by `j` cells, is the
operator on the arc from the cell `i - j` on, turned by `j` cells. The number `i - j` is taken
modulo the length of the ring. `module: sector-clock-chart.chart` -/
theorem arcOp_ringRotation_pow (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] {k n N : ℕ} (h : k + n = N) (T : tensorPow X k ⟶ tensorPow X k)
    (i j : Fin N) (ψ : z.1 ⟶ tensorPow X N) :
    arcOp z X X' h ((i : ℕ) : ℤ) T ((ringRotation z X X' N ^ (j : ℕ)) ψ) =
      (ringRotation z X X' N ^ (j : ℕ)) (arcOp z X X' h (((i - j : Fin N) : ℕ) : ℤ) T ψ) := by
  sorry

end Arc

end Center

end CategoryTheory

namespace CftAnyons

section Code

variable {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- A unitary of the data space that is the word shift on the sparse code. Its powers preserve every
subspace that contains the code, and bring a code word that is read from the cell `k` on back to its
order on the ring. `module: sector-clock-chart.chart` -/
theorem exists_dataRotation [Nonempty V] (hn : 2 ≤ n) (hR : 2 ≤ R) :
    ∃ Sh : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (n * R) → Option V),
      (∀ (k : ℕ), ∀ x ∈ sparsePrefixSpace n R V (n * R),
        (Sh ^ k) x = (wordShift (n * R) (Option V) ^ k) x) ∧
      (∀ (k : ℕ) (d : Fin (n * R) → Option V),
        EuclideanSpace.single d (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) →
        EuclideanSpace.single (fun i ↦ d ((finRotate (n * R) ^ k) i)) (1 : ℂ) ∈
            sparsePrefixSpace n R V (n * R) ∧
          (Sh ^ k) (EuclideanSpace.single (fun i ↦ d ((finRotate (n * R) ^ k) i)) (1 : ℂ)) =
            EuclideanSpace.single d 1) ∧
      ∀ Y : Submodule ℂ (EuclideanSpace ℂ (Fin (n * R) → Option V)),
        sparsePrefixSpace n R V (n * R) ≤ Y → ∀ (k : ℕ) x, (Sh ^ k) x ∈ Y ↔ x ∈ Y := by
  sorry

end Code

namespace MoveEdge

variable {Q : Type*} {n R : ℕ} (hN : 3 ≤ n * R) (δ : ℝ) (e : MoveEdge Q (n * R)) (q : Q)
  (j : Fin (n * R))

include hN

/-- The edge from the idle word to the first sweep word. `module: sector-clock-chart.chart` -/
theorem kind_of_idle_sweep {y : Fin (n * R - 1)} (hy : y.val = 0)
    (hs : e.src = clockPathWord q j .idle) (ht : e.tgt = clockPathWord q j (.sweep y)) :
    e.kind = .emit q ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = 0 ∧ e.weight δ = δ := by
  sorry

/-- An edge between two sweep words. `module: sector-clock-chart.chart` -/
theorem kind_of_sweep_sweep {y y' : Fin (n * R - 1)} (hy : y'.val = y.val + 1)
    (hs : e.src = clockPathWord q j (.sweep y)) (ht : e.tgt = clockPathWord q j (.sweep y')) :
    e.kind = .carry q ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = y.val + 1 ∧ e.weight δ = 1 := by
  sorry

/-- The edge from the finished word to the last sweep word. `module: sector-clock-chart.chart` -/
theorem kind_of_done_sweep {y : Fin (n * R - 1)} (hy : y.val + 2 = n * R)
    (hs : e.src = clockPathWord q j .done) (ht : e.tgt = clockPathWord q j (.sweep y)) :
    e.kind = .absorb q ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = n * R - 1 ∧ e.weight δ = 1 := by
  sorry

/-- The edge from the idle word to the first branch word. `module: sector-clock-chart.chart` -/
theorem kind_of_idle_branch {k : Fin (n * R - 1)} (hk : k.val = 0)
    (hs : e.src = clockPathWord q j .idle) (ht : e.tgt = clockPathWord q j (.branch k)) :
    e.kind = .collect q (by omega) ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = 0 ∧ e.weight δ = δ := by
  sorry

/-- An edge between two branch words. `module: sector-clock-chart.chart` -/
theorem kind_of_branch_branch {k k' : Fin (n * R - 1)} (hk : k'.val = k.val + 1)
    (hs : e.src = clockPathWord q j (.branch k)) (ht : e.tgt = clockPathWord q j (.branch k')) :
    e.kind = .extend q (k.val + 1) (by omega) (by omega) ∧
      ((e.1.2.1 - j : Fin (n * R)) : ℕ) = k.val + 1 ∧ e.weight δ = 1 := by
  sorry

end MoveEdge

end CftAnyons
