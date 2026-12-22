/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PairWord
public import CftAnyons.Results.Fusion.ObjectWords

/-!
# Short words of letters

Part of module `sector-clock-form`, step ⟨1⟩1 and step ⟨2⟩2 of ⟨1⟩7. The gates of the ring
Hamiltonian with charged letters are written with pairs of letters, its states with words. A pair of
letters is a word of two letters up to a unitor. The words of a complete family of letters are
complete.

## Main results

* `CategoryTheory.IsObjectCopies.letterPair`, `CategoryTheory.IsObjectCopies.whiskerRight_unit`:
  the letters of the gates are orthonormal copies.
* `CategoryTheory.sum_dagger_objectWord_comp`: the words of a complete family are complete.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Pairs of orthonormal copies are orthonormal copies. `module: sector-clock-form.form` -/
theorem IsObjectCopies.letterPair {ι : Type*} {A : ι → C} {X : C} {v : ∀ i, A i ⟶ X}
    (hv : IsObjectCopies v) :
    IsObjectCopies (A := fun p : ι × ι ↦ A p.1 ⊗ A p.2) fun p ↦ letterPair (v p.1) (v p.2) := by
  have key (p q : ι × ι) : CategoryTheory.letterPair (v p.1) (v p.2) ≫
      (CategoryTheory.letterPair (v q.1) (v q.2))† =
        (v p.1 ≫ (v q.1)†) ⊗ₘ (v p.2 ≫ (v q.2)†) := by
    change (v p.1 ⊗ₘ (v p.2 ≫ (ρ_ X).inv)) ≫ (v q.1 ⊗ₘ (v q.2 ≫ (ρ_ X).inv))† = _
    simp
  refine ⟨fun p ↦ ?_, fun p q h ↦ ?_⟩
  · rw [key, hv.1, hv.1, id_tensorHom_id]
  · rw [key]
    by_cases h₁ : p.1 = q.1
    · rw [hv.2 p.2 q.2 fun h₂ ↦ h (Prod.ext h₁ h₂), MonoidalPreadditive.tensor_zero]
    · rw [hv.2 _ _ h₁, MonoidalPreadditive.zero_tensor]

/-- Orthonormal copies beside the unit are orthonormal copies. `module: sector-clock-form.form` -/
theorem IsObjectCopies.whiskerRight_unit {ι : Type*} {A : ι → C} {X : C} {v : ∀ i, A i ⟶ X}
    (hv : IsObjectCopies v) : IsObjectCopies (A := fun i ↦ A i ⊗ 𝟙_ C) fun i ↦ v i ▷ 𝟙_ C := by
  refine ⟨fun i ↦ ?_, fun i j h ↦ ?_⟩ <;>
    rw [DaggerMonoidal.dagger_whiskerRight, ← comp_whiskerRight]
  · rw [hv.1, id_whiskerRight]
  · rw [hv.2 i j h, MonoidalPreadditive.zero_whiskerRight]

variable {L : Type*} {A : L → C} {X : C}

omit [Linear ℂ C] [MonoidalCategory C] [IsUnitaryFusionCategory C] in
/-- A diagonal sum over orthonormal copies acts on one of them by its coefficient.
`module: sector-clock-form.form` -/
theorem IsObjectCopies.comp_sum_ite [Fintype L] {x : ∀ l, A l ⟶ X} (hx : IsObjectCopies x)
    (s : L → Prop) [DecidablePred s] (l : L) :
    x l ≫ ∑ l', (if s l' then (x l')† ≫ x l' else 0) = if s l then x l else 0 := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun l' _ h ↦ ?_]
  · split_ifs
    · rw [← Category.assoc, hx.1, Category.id_comp]
    · exact Limits.comp_zero
  · split_ifs
    · rw [← Category.assoc, hx.2 l l' h.symm, Limits.zero_comp]
    · exact Limits.comp_zero

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- The unit at the end of a word of two letters. -/
private theorem tensorHom_tensorHom_id {D E : C} (x : D ⟶ X) (y : E ⟶ X) :
    (x ⊗ₘ (y ⊗ₘ 𝟙 (𝟙_ C))) = D ◁ (ρ_ E).hom ≫ (x ⊗ₘ (y ≫ (ρ_ X).inv)) := by
  rw [whiskerLeft_comp_tensorHom, tensorHom_id, whiskerRight_id]

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- A word of two letters is their pair, up to a unit. `module: sector-clock-form.form` -/
theorem exists_objectWord_two (x : ∀ l, A l ⟶ X) (p : Fin 2 → L) :
    ∃ c : wordObj 2 (fun i ↦ A (p i)) ⟶ A (p 0) ⊗ A (p 1),
      (objectWord 2 fun i ↦ x (p i)) = c ≫ letterPair (x (p 0)) (x (p 1)) :=
  ⟨A (p 0) ◁ (ρ_ (A (p 1))).hom, tensorHom_tensorHom_id _ _⟩

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- A pair of letters is a word of two letters, up to a unit. `module: sector-clock-form.form` -/
theorem exists_letterPair_eq_objectWord (x : ∀ l, A l ⟶ X) (a b : L) :
    ∃ c : A a ⊗ A b ⟶ wordObj 2 (fun i ↦ A ((![a, b] : Fin 2 → L) i)),
      letterPair (x a) (x b) = c ≫ objectWord 2 fun i ↦ x ((![a, b] : Fin 2 → L) i) := by
  refine ⟨(whiskerLeftIso (A a) (ρ_ (A b))).inv, ?_⟩
  exact (Iso.eq_inv_comp _).2 (tensorHom_tensorHom_id (x a) (x b)).symm

/-- A word of two letters is orthogonal to every other pair of letters.
`module: sector-clock-form.form` -/
theorem IsObjectCopies.objectWord_two_comp_dagger {x : ∀ l, A l ⟶ X} (hx : IsObjectCopies x)
    (p : Fin 2 → L) {a b : L} (h : (p 0, p 1) ≠ (a, b)) :
    (CategoryTheory.objectWord 2 fun i ↦ x (p i)) ≫
      (CategoryTheory.letterPair (x a) (x b))† = 0 := by
  obtain ⟨c, hc⟩ := exists_objectWord_two x p
  rw [hc, Category.assoc, hx.letterPair.2 (p 0, p 1) (a, b) h, Limits.comp_zero]

/-- The words of a complete family of letters are complete. `module: sector-clock-form.form` -/
theorem sum_dagger_objectWord_comp [Fintype L] {x : ∀ l, A l ⟶ X}
    (hx : ∑ l, (x l)† ≫ x l = 𝟙 X) (M : ℕ) :
    ∑ u : Fin M → L, (objectWord M fun i ↦ x (u i))† ≫ (objectWord M fun i ↦ x (u i)) =
      𝟙 (tensorPow X M) := by
  induction M with
  | zero =>
    rw [Fintype.sum_unique]
    change (𝟙 (𝟙_ C))† ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
    simp
  | succ M ih =>
    rw [← (Fin.consEquiv fun _ ↦ L).sum_comp, Fintype.sum_prod_type]
    change ∑ l, ∑ u : Fin M → L, (x l ⊗ₘ objectWord M fun i ↦ x (u i))† ≫
      (x l ⊗ₘ objectWord M fun i ↦ x (u i)) = 𝟙 (X ⊗ tensorPow X M)
    simp only [DaggerCategory.dagger_tensorHom, tensorHom_comp_tensorHom]
    simp only [← tensor_sum, ← sum_tensor, ih, hx, id_tensorHom_id]

end CategoryTheory
