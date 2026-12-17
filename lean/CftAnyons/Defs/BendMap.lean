/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Dual
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The bend map of a punctured ring

Let `z = (a, e)` be an object of the centre and `X` an object with dual `X'`. The bend map
`L_X : Hom(a, X ⊗ V) → Hom(a, V ⊗ X)` bends the strand `X` down on the left, takes it past the
puncture `a` by the half-braiding `e` and lets it rise on the right:
`L_X f = ((ev_X ⊗ 1) (1 ⊗ f) e_{X'} ⊗ 1) (1 ⊗ R_X)` with `R_X = ev_X†`.

## Main definitions

* `CategoryTheory.Center.bendLeft`: the first step `g = (ev_X ⊗ 1) (1 ⊗ f)`.
* `CategoryTheory.Center.bend`: the map `L_X`, as a linear map.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

namespace Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism `(ev_X ⊗ 1_V) (1_{X'} ⊗ f)` from `X' ⊗ a` to `V`. `db: left-bend` -/
def bendLeft {a X : C} (X' : C) [ExactPairing X X'] {V : C} (f : a ⟶ X ⊗ V) : X' ⊗ a ⟶ V :=
  X' ◁ f ⊗≫ ε_ X X' ▷ V ⊗≫ 𝟙 V

variable [Preadditive C] [MonoidalPreadditive C] [DaggerCategory C]
  (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- The bend map `L_X : Hom(a, X ⊗ V) → Hom(a, V ⊗ X)` of `z = (a, e)` in the centre, for an object
`X` with dual `X'`. `db: bend-map` -/
def bend (z : Center C) (X X' V : C) [ExactPairing X X'] : (z.1 ⟶ X ⊗ V) →ₗ[R] (z.1 ⟶ V ⊗ X) where
  toFun f := 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ X X')† ⊗≫ ((z.2.β X').hom ≫ bendLeft X' f) ▷ X
  map_add' f g := by simp [bendLeft, monoidalComp]
  map_smul' r f := by simp [bendLeft, monoidalComp]

variable {R}

theorem bend_apply (z : Center C) (X X' V : C) [ExactPairing X X'] (f : z.1 ⟶ X ⊗ V) :
    bend R z X X' V f = (ρ_ z.1).inv ≫ z.1 ◁ (ε_ X X')† ≫ (α_ _ _ _).inv ≫ (z.2.β X').hom ▷ X ≫
      (X' ◁ f) ▷ X ≫ (α_ _ _ _).inv ▷ X ≫ (ε_ X X' ▷ V) ▷ X ≫ (λ_ V).hom ▷ X := by
  simp only [bend, bendLeft, LinearMap.coe_mk, AddHom.coe_mk]
  monoidal

end Center

end CategoryTheory
