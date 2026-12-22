/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.ProbeSeam
public import CftAnyons.Results.Carrier.SectorClockChart.Pieces

/-!
# The moves of the clock on words read from the mark

Module `sector-clock-chart`, the relative moves for arbitrary letters. The ring has `N` cells, `N`
need not be a successor by its form. Unit letters are given by their morphisms. The value at a cell
that carries a charged letter is not used.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing CftAnyons

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The word with one charged letter depends only on the unit letters in the other cells. -/
theorem markWord_id_congr {b : C} (c : b ⟶ X) {M : ℕ} (j : Fin M) (w w' : Fin M → (𝟙_ C ⟶ X))
    (h : ∀ i, i ≠ j → w i = w' i) : markWord c id M j w = markWord c id M j w' := by
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    cases j using Fin.cases with
    | zero =>
      have e : Fin.tail w = Fin.tail w' := funext fun i ↦ h i.succ i.succ_ne_zero
      rw [markWord_zero, markWord_zero, e]
    | succ j =>
      rw [markWord_succ, markWord_succ, h 0 j.succ_ne_zero.symm,
        ih j (Fin.tail w) (Fin.tail w') fun i hi ↦ h i.succ fun e ↦ hi (Fin.succ_injective _ e)]

/-- Unit letters given by labels and by their morphisms. -/
theorem markWord_id_comp {b : C} (c : b ⟶ X) {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) {M : ℕ}
    (j : Fin M) (w : Fin M → ι) : markWord c v M j w = markWord c id M j fun i ↦ v (w i) := by
  have unit (M : ℕ) (w : Fin M → ι) : unitWord v M w = unitWord id M fun i ↦ v (w i) := by
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [unitWord_succ, unitWord_succ, ih (Fin.tail w)]
      rfl
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    cases j using Fin.cases with
    | zero =>
      rw [markWord_zero, markWord_zero, unit _ (Fin.tail w)]
      rfl
    | succ j =>
      rw [markWord_succ, markWord_succ, ih j (Fin.tail w)]
      rfl

/-- The word with a mark in the first cell, with its second cell split off. -/
private theorem markWord_zero_eq_pairWord {b : C} (c : b ⟶ X) {M : ℕ}
    (w : Fin (M + 2) → (𝟙_ C ⟶ X)) :
    markWord c id (M + 2) 0 w = (ρ_ b).inv ≫ pairWord c (w 1) id (M + 1) 0 (Fin.tail w) := by
  rw [markWord_zero, pairWord, markWord_zero, unitWord_succ, unitors_inv_equal]
  rfl

end Words

namespace Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C] (z : Center C) (X X' : C) [ExactPairing X X']
  {A b c : C} {m N : ℕ}

/-- Emission of the moving letter to the right of the mark. -/
theorem arcOp_markWord_emit [NeZero N] (hN : N - 1 + 1 = N) (h : 2 + m = N) (β₀ : b ⟶ X)
    (β : A ⟶ X) (γ : c ⟶ X) (T : tensorPow X 2 ⟶ tensorPow X 2) (K : b ⟶ A ⊗ c)
    (u : Fin N → (𝟙_ C ⟶ X)) (u' : Fin (N - 1) → (𝟙_ C ⟶ X))
    (hT : letterPair β₀ (u ⟨1, by omega⟩) ≫ T = ((ρ_ b).hom ≫ K) ≫ letterPair β γ)
    (hu : ∀ i : Fin (N - 1), i.val ≠ 0 → u' i = u ⟨i + 1, by omega⟩) (g : z.1 ⟶ b)
    (y : Fin (N - 1)) (hy : y.val = 0) :
    arcOp z X X' h 0 T (g ≫ markWord β₀ id N 0 u) = (g ≫ K) ≫ pairWord β γ id (N - 1) y u' ≫
      eqToHom (congrArg (tensorPow X) hN) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain rfl : m = M := by omega
  obtain rfl : y = (0 : Fin (m + 1)) := Fin.ext hy
  rw [eqToHom_refl, Category.comp_id]
  refine (arcOp_zero_comp_markWord_of_emit z X X' id β β₀ γ T (u 1) K ?_ h g u rfl).trans ?_
  · refine (congrArg ((ρ_ b).inv ≫ ·) hT).trans ?_
    simp
  · refine congrArg ((g ≫ K) ≫ ·) (congrArg (β ⊗ₘ ·) (markWord_id_congr _ _ _ _ fun i hi ↦ ?_))
    exact (hu i fun e ↦ hi (Fin.ext e)).symm

/-- One step of the moving letter. -/
theorem arcOp_pairWord_carry (hN : N - 1 + 1 = N) (h : 2 + m = N) (β : A ⟶ X) (γ γ' : c ⟶ X)
    (T : tensorPow X 2 ⟶ tensorPow X 2) (y y' : Fin (N - 1)) (hy : y'.val = y.val + 1)
    (w w' : Fin (N - 1) → (𝟙_ C ⟶ X))
    (hT : letterPair γ (w y') ≫ T = ((ρ_ c).hom ≫ (λ_ c).inv) ≫ letterPair (w' y) γ')
    (hw : ∀ i, i ≠ y → i ≠ y' → w' i = w i) (g : z.1 ⟶ A ⊗ c) :
    arcOp z X X' h ((y + 1 : ℕ) : ℤ) T (g ≫ pairWord β γ id (N - 1) y w ≫
        eqToHom (congrArg (tensorPow X) hN)) =
      g ≫ pairWord β γ' id (N - 1) y' w' ≫ eqToHom (congrArg (tensorPow X) hN) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain rfl : m = M := by omega
  obtain ⟨x, rfl⟩ : ∃ x : Fin m, x.castSucc = y := ⟨⟨y, by omega⟩, rfl⟩
  obtain rfl : y' = x.succ := Fin.ext hy
  rw [eqToHom_refl, Category.comp_id, Category.comp_id]
  refine (arcOp_comp_pairWord_step z X X' id β γ γ' T (w x.succ) (w' x.castSucc) ?_ h g x w
    rfl).trans ?_
  · refine (congrArg ((ρ_ c).inv ≫ ·) hT).trans ?_
    simp
  · refine congrArg (g ≫ ·) (congrArg (β ⊗ₘ ·) (markWord_id_congr _ _ _ _ fun i hi ↦ ?_))
    by_cases hx : i = x.castSucc
    · rw [hx, Function.update_self]
    · rw [Function.update_of_ne hx, hw i hx hi]

/-- Emission of the moving letter across the seam. -/
theorem arcOp_markWord_absorb (hz : z.2.IsUnitary) (a' c' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [IsStandard X X'] [ExactPairing c c'] [IsStandard c c'] [NeZero N]
    (hN : N - 1 + 1 = N) (h : 2 + m = N) (β₀ : b ⟶ X) (β : A ⟶ X) (γ : c ⟶ X)
    (T : tensorPow X 2 ⟶ tensorPow X 2) (K : b ⟶ c ⊗ A) (u : Fin N → (𝟙_ C ⟶ X))
    (y : Fin (N - 1)) (hy : y.val + 2 = N) (u' : Fin (N - 1) → (𝟙_ C ⟶ X))
    (hT : letterPair (u ⟨N - 1, by omega⟩) β₀ ≫ T = ((λ_ b).hom ≫ K) ≫ letterPair γ β)
    (hu : ∀ i : Fin (N - 1), i ≠ y → u' i = u ⟨i + 1, by omega⟩) (g : z.1 ⟶ b) :
    arcOp z X X' h ((N - 1 : ℕ) : ℤ) T (g ≫ markWord β₀ id N 0 u) =
      bend ℂ z c c' A (g ≫ K) ≫ pairWord β γ id (N - 1) y u' ≫
        eqToHom (congrArg (tensorPow X) hN) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain rfl : m = M := by omega
  obtain rfl : y = Fin.last m := Fin.ext (by simpa using hy)
  rw [eqToHom_refl, Category.comp_id]
  refine (arcOp_last_comp_markWord (c' := c') z hz a' X X' id β β₀ γ T (u (Fin.last _)) K ?_ h g u
    rfl).trans ?_
  · refine (congrArg ((λ_ b).inv ≫ ·) hT).trans ?_
    simp
  · refine congrArg (bend ℂ z c c' A (g ≫ K) ≫ ·)
      (congrArg (β ⊗ₘ ·) (markWord_id_congr _ _ _ _ fun i hi ↦ ?_))
    exact (hu i hi).symm

/-- An operator on the mark and the unit letter behind it, which keeps the object of the mark. -/
theorem arcOp_markWord_zero [NeZero N] (h : 2 + m = N) (β β' : b ⟶ X)
    (T : tensorPow X 2 ⟶ tensorPow X 2) (u u' : Fin N → (𝟙_ C ⟶ X))
    (hT : letterPair β (u ⟨1, by omega⟩) ≫ T = letterPair β' (u' ⟨1, by omega⟩))
    (hu : ∀ i : Fin N, 2 ≤ i.val → u' i = u i) (g : z.1 ⟶ b) :
    arcOp z X X' h 0 T (g ≫ markWord β id N 0 u) = g ≫ markWord β' id N 0 u' := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain rfl : m = M := by omega
  refine (arcOp_zero_comp_markWord_of_emit z X X' id β' β (u' 1) T (u 1) (ρ_ b).inv
    (congrArg ((ρ_ b).inv ≫ ·) hT) h g u rfl).trans ?_
  rw [markWord_zero_eq_pairWord β' u', Category.assoc]
  refine congrArg (fun t ↦ g ≫ (ρ_ b).inv ≫ (β' ⊗ₘ t)) (markWord_id_congr _ _ _ _ fun i hi ↦ ?_)
  refine (hu i.succ ?_).symm
  have : i.val ≠ 0 := fun e ↦ hi (Fin.ext e)
  simp only [Fin.val_succ]
  omega

/-- The hop of the mark to the next cell is the rotation of the word in which the unit letter that
the mark has passed comes last. -/
theorem arcOp_markWord_hop (hz : z.2.IsUnitary) [IsStandard X X'] [NeZero N] (h : 2 + m = N)
    (β β' : b ⟶ X) (T : tensorPow X 2 ⟶ tensorPow X 2) (u u' : Fin N → (𝟙_ C ⟶ X))
    (hT : letterPair β (u ⟨1, by omega⟩) ≫ T =
      ((ρ_ b).hom ≫ (λ_ b).inv) ≫ letterPair (u' ⟨N - 1, by omega⟩) β')
    (hu : ∀ (i : ℕ) (_ : 1 ≤ i) (hi : i + 1 < N), u' ⟨i, by omega⟩ = u ⟨i + 1, hi⟩)
    (g : z.1 ⟶ b) :
    arcOp z X X' h 0 T (g ≫ markWord β id N 0 u) =
      ringRotation z X X' N (g ≫ markWord β' id N 0 u') := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain rfl : m = M := by omega
  refine (arcOp_zero_comp_markWord_of_emit z X X' id (u' (Fin.last _)) β β' T (u 1) (λ_ b).inv
    ?_ h g u rfl).trans ?_
  · refine (congrArg ((ρ_ b).inv ≫ ·) hT).trans ?_
    simp
    rfl
  · have e := ringRotation_pow_comp_markWord_zero z hz X X' β' id g (1 : Fin (m + 2)) u'
    have h1 : ((1 : Fin (m + 2)) : ℕ) = 1 := rfl
    rw [h1, pow_one, pow_one] at e
    refine .trans ?_ e.symm
    rw [show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, markWord_succ, Category.assoc]
    refine congrArg (g ≫ (λ_ b).inv ≫ ·) (congrArg₂ (· ⊗ₘ ·) ?_
      (markWord_id_congr _ _ _ _ fun i hi ↦ ?_))
    · refine congrArg u' ?_
      rw [Equiv.Perm.inv_def, eq_comm, Equiv.symm_apply_eq, finRotate_last]
    · have hi' : i.val ≠ 0 := fun e ↦ hi (Fin.ext e)
      have e : (finRotate (m + 2))⁻¹ i.succ = i.castSucc := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
      refine ((congrArg u' e).trans ?_).symm
      exact hu i.val (by omega) (by omega)

end Center

end CategoryTheory
