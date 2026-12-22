/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MarkWord

/-!
# Words with a mark and a moving letter

The word of a ring with a mark letter in the cell `0`, a moving letter in a later cell and unit
letters in the other cells, and the pair of two letters on two cells.

## Main definitions

* `CategoryTheory.pairWord`: the word with a mark and a moving letter.
* `CategoryTheory.letterPair`: the pair of two letters, as a morphism into the tensor square.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory

/-- The word with the mark letter `β` in the cell `0`, the moving letter `γ` in the cell `y + 1` and
the unit letters `v (w i)` in the cells `i + 1`, `i ≠ y`. `db: pair-word` -/
def pairWord {C : Type u} [Category.{v} C] [MonoidalCategory C] {A c X : C} {ι : Type*} (β : A ⟶ X)
    (γ : c ⟶ X) (v : ι → (𝟙_ C ⟶ X)) (M : ℕ) (y : Fin M) (w : Fin M → ι) :
    A ⊗ c ⟶ tensorPow X (M + 1) := β ⊗ₘ markWord γ v M y w

/-- The pair of letters `x ⊗ y`, read as a morphism into the tensor power with two factors.
`db: letter-pair` -/
def letterPair {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B X : C} (x : A ⟶ X)
    (y : B ⟶ X) : A ⊗ B ⟶ tensorPow X 2 := x ⊗ₘ (y ≫ (ρ_ X).inv)

end CategoryTheory
