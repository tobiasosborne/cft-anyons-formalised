/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorPower
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Words of unit copies

A word of maps from the unit to an object gives a map into the corresponding tensor power.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {X : C} {ι : Type*}

/-- The tensor of the letters of a word in the chosen maps from the unit. `db: unit-word` -/
def unitWord {X : C} {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) :
    (M : ℕ) → (Fin M → ι) → (𝟙_ C ⟶ tensorPow X M)
  | 0, _ => 𝟙 _
  | M + 1, w => (λ_ (𝟙_ C)).inv ≫ (v (w 0) ⊗ₘ unitWord v M (Fin.tail w))

/-- The empty word gives the identity of the unit. `db: unit-word` -/
@[simp]
theorem unitWord_zero (v : ι → (𝟙_ C ⟶ X)) (w : Fin 0 → ι) : unitWord v 0 w = 𝟙 _ := rfl

/-- A nonempty word is the tensor of its first letter and its tail. `db: unit-word` -/
theorem unitWord_succ (v : ι → (𝟙_ C ⟶ X)) (M : ℕ) (w : Fin (M + 1) → ι) :
    unitWord v (M + 1) w = (λ_ (𝟙_ C)).inv ≫ (v (w 0) ⊗ₘ unitWord v M (Fin.tail w)) := rfl

/-- The map of a one-letter word is the letter with the terminal unit inserted. `db: unit-word` -/
theorem unitWord_one (v : ι → (𝟙_ C ⟶ X)) (w : Fin 1 → ι) :
    unitWord v 1 w = v (w 0) ≫ (ρ_ X).inv := by
  rw [unitWord_succ, unitWord_zero]
  change (λ_ (𝟙_ C)).inv ≫ (v (w 0) ⊗ₘ 𝟙 (𝟙_ C)) = _
  monoidal

/-- Word concatenation is the tensor of the two words followed by regrouping. `db: unit-word` -/
@[reassoc]
theorem unitWord_append (v : ι → (𝟙_ C ⟶ X)) {k n M : ℕ} (h : k + n = M)
    (u : Fin k → ι) (r : Fin n → ι) :
    (λ_ (𝟙_ C)).inv ≫ (unitWord v k u ⊗ₘ unitWord v n r) ≫ (tensorPowIso X h).hom =
      unitWord v M (Fin.append u r ∘ Fin.cast h.symm) := by
  induction k generalizing M with
  | zero =>
    obtain rfl : M = n := by omega
    have e : Fin.append u r ∘ Fin.cast h.symm = r := by
      funext i
      exact (congrArg (Fin.append u r) (Fin.ext (by simp))).trans (Fin.append_right u r i)
    rw [e, unitWord_zero, tensorPowIso_zero]
    change (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ unitWord v M r) ≫ _ = _
    monoidal
  | succ k ih =>
    obtain ⟨M, rfl⟩ : ∃ L, M = L + 1 := ⟨k + n, by omega⟩
    have h' : k + n = M := by omega
    have e : Fin.append u r ∘ Fin.cast h.symm =
        Fin.cons (u 0) (Fin.append (Fin.tail u) r ∘ Fin.cast h'.symm) := by
      conv_lhs => rw [← Fin.cons_self_tail u, Fin.append_cons]
      funext i
      cases i using Fin.cases <;> rfl
    rw [e, unitWord_succ, unitWord_succ, Fin.cons_zero, Fin.tail_cons,
      tensorPowIso_succ_hom X h h', ← ih h' (Fin.tail u)]
    monoidal

end CategoryTheory
