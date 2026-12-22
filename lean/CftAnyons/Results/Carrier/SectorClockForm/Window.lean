/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.SectorWord

/-!
# Gates with charged letters on the states of a clock word

Module `sector-clock-form`, steps ⟨1⟩1 to ⟨1⟩9.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory ExactPairing ContinuousLinearMap CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Pairs of orthonormal copies are orthonormal copies. -/
theorem IsObjectCopies.letterPair {ι : Type*} {A : ι → C} {X : C} {v : ∀ i, A i ⟶ X}
    (hv : IsObjectCopies v) :
    IsObjectCopies (A := fun p : ι × ι ↦ A p.1 ⊗ A p.2) fun p ↦ letterPair (v p.1) (v p.2) := by
  sorry

/-- Orthonormal copies beside the unit are orthonormal copies. -/
theorem IsObjectCopies.whiskerRight_unit {ι : Type*} {A : ι → C} {X : C} {v : ∀ i, A i ⟶ X}
    (hv : IsObjectCopies v) : IsObjectCopies (A := fun i ↦ A i ⊗ 𝟙_ C) fun i ↦ v i ▷ 𝟙_ C := by
  sorry

namespace Center

variable {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
  (z : Center C) (a' X X' : C) [ExactPairing z.1 a'] [ExactPairing X X']

section readPair

/-- Reading is linear in the morphism. -/
theorem readPair_add (h : 2 ≤ n * R) (j : ℤ) {Z : C} (g g' : tensorPow X 2 ⟶ Z) :
    readPair z a' X X' h j (g + g') = readPair z a' X X' h j g + readPair z a' X X' h j g' := by
  sorry

/-- Reading is linear in the morphism. -/
theorem readPair_smul (h : 2 ≤ n * R) (j : ℤ) {Z : C} (c : ℂ) (g : tensorPow X 2 ⟶ Z) :
    readPair z a' X X' h j (c • g) = c • readPair z a' X X' h j g := by
  sorry

/-- The arc operator of a square on two cells is the square of the reading. -/
theorem ringOp_arcOp_comp_dagger (hz : z.2.IsUnitary) [IsStandard z.1 a'] [IsStandard X X']
    (h : 2 ≤ n * R) (j : ℤ) {Z : C} (g : tensorPow X 2 ⟶ Z) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) j (g ≫ g†)) =
      adjoint (readPair z a' X X' h j g) ∘L readPair z a' X X' h j g := by
  sorry

end readPair

variable {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}
  {w w' : Fin (n * R) → ClockLetter Q (n * R)}

/-- The states of different clock words are orthogonal. -/
theorem wordSector_orthogonal (hv : IsObjectCopies v) (hw : w ≠ w') :
    wordSector z a' X v w ⟂ wordSector z a' X v w' := by
  sorry

/-- The map of the word sectors is an isometry. -/
theorem adjoint_wordSectorMap_comp_self [DecidableEq Q] (hv : IsObjectCopies v) :
    adjoint (wordSectorMap z a' X v) ∘L wordSectorMap z a' X v = 1 := by
  sorry

/-- The range of the map of the word sectors is the sum of the word sectors. -/
theorem range_wordSectorMap [DecidableEq Q] :
    LinearMap.range (wordSectorMap z a' X v).toLinearMap = ⨆ w, wordSector z a' X v w := by
  sorry

/-- An operator that maps every word sector into the range of `J` satisfies `T J = J J† T J`. -/
theorem comp_wordSectorMap_eq [DecidableEq Q] (hv : IsObjectCopies v)
    {S : RingSpace z a' X (n * R) →L[ℂ] RingSpace z a' X (n * R)}
    (hS : ∀ w, ∀ ψ ∈ wordSector z a' X v w, S ψ ∈ LinearMap.range (wordSectorMap z a' X v).toLinearMap) :
    S ∘L wordSectorMap z a' X v =
      wordSectorMap z a' X v ∘L adjoint (wordSectorMap z a' X v) ∘L S ∘L wordSectorMap z a' X v := by
  sorry

section standard

variable (hz : z.2.IsUnitary) [IsStandard z.1 a'] [IsStandard X X'] (hv : IsObjectCopies v)
  (h : 2 ≤ n * R) (j : Fin (n * R))
include hz hv

/-- The states on which no cell is unused are those of the word sectors. -/
theorem range_wordSectorMap_eq_iInf [DecidableEq Q] :
    LinearMap.range (wordSectorMap z a' X v).toLinearMap =
      ⨅ j, LinearMap.ker (unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega) j).toLinearMap := by
  sorry

/-- Reading a pair of letters that the clock word does not have at the two cells gives zero. -/
theorem readPair_letterPair_eq_zero {a b : SectorLetter Q n R V} (hw : (w j, w (finRotate _ j)) ≠ (a.1, b.1))
    {Z : C} (g : T.obj a.1 ⊗ T.obj b.1 ⟶ Z) {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    readPair z a' X X' h (j : ℕ) ((letterPair (v a) (v b))† ≫ g) ψ = 0 := by
  sorry

/-- Two states whose clock words differ outside the two cells stay orthogonal when these are read. -/
theorem inner_readPair_eq_zero {i : Fin (n * R)} (hj : i ≠ j) (hj' : i ≠ finRotate _ j) (hw : w i ≠ w' i)
    {Z : C} (g g' : tensorPow X 2 ⟶ Z) {ψ ψ'} (hψ : ψ ∈ wordSector z a' X v w)
    (hψ' : ψ' ∈ wordSector z a' X v w') :
    ⟪readPair z a' X X' h (j : ℕ) g ψ, readPair z a' X X' h (j : ℕ) g' ψ'⟫_ℂ = 0 := by
  sorry

/-- A gate from one pair of letters to another replaces the two clock letters. -/
theorem arcOp_letterPair_mem {a b c d : SectorLetter Q n R V} (hw : (w j, w (finRotate _ j)) = (a.1, b.1))
    (t : T.obj a.1 ⊗ T.obj b.1 ⟶ T.obj c.1 ⊗ T.obj d.1) {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
      ((letterPair (v a) (v b))† ≫ t ≫ letterPair (v c) (v d))) ψ ∈
        wordSector z a' X v (replacePair w j (c.1, d.1)) := by
  sorry

/-- A gate from a pair of letters that the clock word does not have at the two cells gives zero. -/
theorem arcOp_letterPair_eq_zero {a b : SectorLetter Q n R V} (hw : (w j, w (finRotate _ j)) ≠ (a.1, b.1))
    (g : T.obj a.1 ⊗ T.obj b.1 ⟶ tensorPow X 2) {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
      ((letterPair (v a) (v b))† ≫ g)) ψ = 0 := by
  sorry

open Classical in
/-- The projection onto the pairs of letters with a property of their clock letters is diagonal. -/
theorem arcOp_sum_letterPair (r : ClockLetter Q (n * R) → ClockLetter Q (n * R) → Prop) {ψ}
    (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
      (∑ a : SectorLetter Q n R V, ∑ b : SectorLetter Q n R V,
        if r a.1 b.1 then (letterPair (v a) (v b))† ≫ letterPair (v a) (v b) else 0)) ψ =
      if r (w j) (w (finRotate _ j)) then ψ else 0 := by
  sorry

/-- A gate between two letters on one cell with the same clock letter keeps the clock word. -/
theorem arcOp_letter_mem {a b : SectorLetter Q n R V} (hab : a.1 = b.1)
    (t : T.obj a.1 ⟶ T.obj b.1) {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) (j : ℕ)
      (((v a)† ≫ t ≫ v b) ▷ 𝟙_ C)) ψ ∈ wordSector z a' X v w := by
  sorry

open Classical in
/-- The projection onto the letters with a property of their clock letter is diagonal. -/
theorem arcOp_letterProjection (s : ClockLetter Q (n * R) → Prop) {ψ}
    (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) (j : ℕ)
      (letterProjection v fun a ↦ s a.1)) ψ = if s (w j) then ψ else 0 := by
  sorry

end standard

end Center

end CategoryTheory
