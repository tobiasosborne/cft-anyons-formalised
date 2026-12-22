/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitWord

/-!
# Words with one charged letter

A word of maps from the unit to an object, with the letter of one cell replaced by a map from
another object, gives a map into the corresponding tensor power.

## Main definitions

* `CategoryTheory.markWord`: the word with one charged letter.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory

/-- The word with the charged letter `c` in the cell `j` and the unit letters `v (w i)` in the other
cells. The value `w j` is not used. `db: mark-word` -/
def markWord {C : Type u} [Category.{v} C] [MonoidalCategory C] {b X : C} {ι : Type*}
    (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) : (M : ℕ) → Fin M → (Fin M → ι) → (b ⟶ tensorPow X M)
  | 0, j, _ => j.elim0
  | M + 1, j, w => Fin.cases ((ρ_ b).inv ≫ (c ⊗ₘ unitWord v M (Fin.tail w)))
      (fun i ↦ (λ_ b).inv ≫ (v (w 0) ⊗ₘ markWord c v M i (Fin.tail w))) j

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {b X : C} {ι : Type*}

/-- The word with the charged letter in the first cell. `db: mark-word` -/
theorem markWord_zero (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) (M : ℕ) (w : Fin (M + 1) → ι) :
    markWord c v (M + 1) 0 w = (ρ_ b).inv ≫ (c ⊗ₘ unitWord v M (Fin.tail w)) := rfl

/-- The word with the charged letter in a later cell. `db: mark-word` -/
theorem markWord_succ (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) (M : ℕ) (j : Fin M)
    (w : Fin (M + 1) → ι) :
    markWord c v (M + 1) j.succ w =
      (λ_ b).inv ≫ (v (w 0) ⊗ₘ markWord c v M j (Fin.tail w)) := rfl

/-- The word of one cell is the charged letter with the terminal unit inserted. `db: mark-word` -/
theorem markWord_one (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) (w : Fin 1 → ι) :
    markWord c v 1 0 w = c ≫ (ρ_ X).inv := by
  rw [markWord_zero, unitWord_zero]
  change (ρ_ b).inv ≫ (c ⊗ₘ 𝟙 (𝟙_ C)) = _
  monoidal

end CategoryTheory
