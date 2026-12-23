/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MarkWord
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Words are linear in every letter

The word of linear combinations of letters is the combination of the words, for words of maps from
the unit and for words with one charged letter.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

omit [Linear ℂ C] [MonoidalLinear ℂ C] in
private theorem comp_sum_tensor_sum {S A A' X Z : C} {J K : Type*} [Fintype J] [Fintype K]
    (r : S ⟶ A ⊗ A') (f : J → (A ⟶ X)) (h : K → (A' ⟶ Z)) :
    r ≫ ((∑ j, f j) ⊗ₘ ∑ k, h k) = ∑ j, ∑ k, r ≫ (f j ⊗ₘ h k) := by
  simp only [tensorHom_def, sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp,
    Preadditive.comp_sum]
  exact Finset.sum_comm

private theorem comp_smul_tensor_smul {S A A' X Z : C} (r : S ⟶ A ⊗ A') (a b : ℂ) (f : A ⟶ X)
    (h : A' ⟶ Z) : r ≫ ((a • f) ⊗ₘ (b • h)) = (a * b) • (r ≫ (f ⊗ₘ h)) := by
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

/-- One step of the expansion of a word: the first letter and the rest are combinations. -/
private theorem comp_tensor_expand {S A A' X : C} {N : ℕ} {J : Type*} [Fintype J]
    (r : S ⟶ A ⊗ A') (a : Fin (N + 1) → J → ℂ) (f : J → (A ⟶ X))
    (F : (Fin N → J) → (A' ⟶ tensorPow X N)) (G : (Fin (N + 1) → J) → (S ⟶ tensorPow X (N + 1)))
    (hG : ∀ j z, G (Fin.cons j z) = r ≫ (f j ⊗ₘ F z)) :
    r ≫ ((∑ j, a 0 j • f j) ⊗ₘ ∑ z, (∏ p, a (Fin.succ p) (z p)) • F z) =
      ∑ z, (∏ p, a p (z p)) • G z := by
  refine (comp_sum_tensor_sum r _ _).trans ?_
  rw [← (Fin.consEquiv fun _ ↦ J).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  change _ = (∏ p, a p ((Fin.cons j z : Fin (N + 1) → J) p)) • G (Fin.cons j z)
  rw [comp_smul_tensor_smul, hG, Fin.prod_univ_succ]
  rfl

/-- A word is linear in every letter: the word of sums is the sum of the words. `db: unit-word` -/
theorem unitWord_sum {X : C} {J : Type*} [Fintype J] (k : J → (𝟙_ C ⟶ X)) :
    ∀ (N : ℕ) (a : Fin N → J → ℂ), unitWord id N (fun p ↦ ∑ z, a p z • k z) =
      ∑ z : Fin N → J, (∏ p, a p (z p)) • unitWord id N fun p ↦ k (z p) := by
  intro N
  induction N with
  | zero =>
    intro a
    rw [Fintype.sum_unique (ι := Fin 0 → J), Fin.prod_univ_zero]
    exact (one_smul ℂ _).symm
  | succ N ih =>
    intro a
    refine Eq.trans ?_ (comp_tensor_expand (λ_ (𝟙_ C)).inv a k
      (fun z ↦ unitWord id N fun p ↦ k (z p)) (fun z ↦ unitWord id (N + 1) fun p ↦ k (z p))
      fun j z ↦ rfl)
    exact congrArg (fun f ↦ (λ_ (𝟙_ C)).inv ≫ ((∑ z, a 0 z • k z) ⊗ₘ f)) (ih fun p ↦ a p.succ)

/-- A word with one charged letter is linear in every letter: if all letters are combinations over
the same index, the word is the sum of the words. `db: mark-word` -/
theorem markWord_sum {b X : C} {J : Type*} [Fintype J] (c : J → (b ⟶ X)) (k : J → (𝟙_ C ⟶ X)) :
    ∀ (N : ℕ) (j : Fin N) (a : Fin N → J → ℂ),
      markWord (∑ z, a j z • c z) id N j (fun p ↦ ∑ z, a p z • k z) =
        ∑ z : Fin N → J, (∏ p, a p (z p)) • markWord (c (z j)) id N j fun p ↦ k (z p) := by
  intro N
  induction N with
  | zero => exact fun j ↦ j.elim0
  | succ N ih =>
    intro j a
    cases j using Fin.cases with
    | zero =>
      refine Eq.trans ?_ (comp_tensor_expand (ρ_ b).inv a c
        (fun z ↦ unitWord id N fun p ↦ k (z p))
        (fun z ↦ markWord (c (z 0)) id (N + 1) 0 fun p ↦ k (z p)) fun j z ↦ rfl)
      exact congrArg (fun f ↦ (ρ_ b).inv ≫ ((∑ z, a 0 z • c z) ⊗ₘ f))
        (unitWord_sum k N fun p ↦ a p.succ)
    | succ j =>
      refine Eq.trans ?_ (comp_tensor_expand (λ_ b).inv a k
        (fun z ↦ markWord (c (z j)) id N j fun p ↦ k (z p))
        (fun z ↦ markWord (c (z j.succ)) id (N + 1) j.succ fun p ↦ k (z p)) fun j z ↦ rfl)
      exact congrArg (fun f ↦ (λ_ b).inv ≫ ((∑ z, a 0 z • k z) ⊗ₘ f)) (ih j fun p ↦ a p.succ)

/-- A word with one charged letter is linear in the charged letter. `db: mark-word` -/
theorem markWord_sum_smul {b X : C} {ι J : Type*} [Fintype J] (a : J → ℂ) (c : J → (b ⟶ X))
    (v : ι → (𝟙_ C ⟶ X)) {N : ℕ} (j : Fin N) (w : Fin N → ι) :
    markWord (∑ z, a z • c z) v N j w = ∑ z, a z • markWord (c z) v N j w := by
  induction N with
  | zero => exact j.elim0
  | succ N ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [markWord_zero, tensorHom_def, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
        Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
      rfl
    | succ j =>
      simp only [markWord_succ, ih, tensorHom_def, whiskerLeft_sum,
        MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum, Linear.comp_smul]
      rfl

end CategoryTheory
