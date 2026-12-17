/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Dual
public import Mathlib.Basic.Complex.Basic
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
* `CategoryTheory.Center.bendEquiv`: the map `L_X` over `ℂ`, as a linear isomorphism.

## Main results

* `CategoryTheory.Center.bend_comp_whiskerLeft`: the bend map is natural in the remainder `V`.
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

/-- The left bend is natural in the remainder. -/
@[reassoc]
theorem bendLeft_comp_whiskerLeft {a X : C} (X' : C) [ExactPairing X X'] {V W : C} (f : a ⟶ X ⊗ V)
    (q : V ⟶ W) : bendLeft X' (f ≫ X ◁ q) = bendLeft X' f ≫ q := by
  calc
    _ = X' ◁ f ⊗≫ ((X' ⊗ X) ◁ q ≫ ε_ X X' ▷ W) ⊗≫ 𝟙 W := by rw [bendLeft]; monoidal
    _ = _ := by rw [whisker_exchange, bendLeft]; monoidal

/-- The left bend is natural in the source. -/
@[reassoc]
theorem bendLeft_comp {a b X : C} (X' : C) [ExactPairing X X'] {V : C} (g : b ⟶ a)
    (f : a ⟶ X ⊗ V) : bendLeft X' (g ≫ f) = X' ◁ g ≫ bendLeft X' f := by
  simp only [bendLeft]; monoidal

/-- The strand `X` can be bent back up. -/
theorem bendLeft_coevaluation {a X : C} (X' : C) [ExactPairing X X'] {V : C} (p : X' ⊗ a ⟶ V) :
    bendLeft X' (𝟙 a ⊗≫ η_ X X' ▷ a ⊗≫ X ◁ p) = p := by
  calc
    _ = 𝟙 _ ⊗≫ X' ◁ η_ X X' ▷ a ⊗≫ ((X' ⊗ X) ◁ p ≫ ε_ X X' ▷ V) ⊗≫ 𝟙 V := by
      rw [bendLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ▷ a ⊗≫ p := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- A morphism is recovered from its left bend. -/
theorem coevaluation_bendLeft {a X : C} (X' : C) [ExactPairing X X'] {V : C} (f : a ⟶ X ⊗ V) :
    𝟙 a ⊗≫ η_ X X' ▷ a ⊗≫ X ◁ bendLeft X' f = f := by
  calc
    _ = 𝟙 a ⊗≫ (η_ X X' ▷ a ≫ (X ⊗ X') ◁ f) ⊗≫ X ◁ ε_ X X' ▷ V ⊗≫ 𝟙 _ := by
      rw [bendLeft]; monoidal
    _ = f ⊗≫ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ▷ V ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

section Dagger

variable [DaggerCategory C] [DaggerMonoidal C]

/-- The last step `q ↦ (q ⊗ 1) (1 ⊗ R_X)` of the bend map can be undone. -/
private theorem bendRight_aux {a X V : C} (X' : C) [ExactPairing X X'] (q : a ⊗ X' ⟶ V) :
    (𝟙 a ⊗≫ a ◁ (ε_ X X')† ⊗≫ q ▷ X) ▷ X' ⊗≫ V ◁ (η_ X X')† ⊗≫ 𝟙 V = q := by
  have h := @ExactPairing.evaluation_coevaluation'' C _ _ X' X (ExactPairing.daggerSwap X X')
  change (ε_ X X')† ▷ X' ⊗≫ X' ◁ (η_ X X')† = _ at h
  calc
    _ = 𝟙 _ ⊗≫ a ◁ (ε_ X X')† ▷ X' ⊗≫ (q ▷ (X ⊗ X') ≫ V ◁ (η_ X X')†) ⊗≫ 𝟙 V := by monoidal
    _ = 𝟙 _ ⊗≫ a ◁ ((ε_ X X')† ▷ X' ⊗≫ X' ◁ (η_ X X')†) ⊗≫ q := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

/-- A morphism `a ⟶ V ⊗ X` is recovered from the strand `X` bent down on the right. -/
private theorem bendRight_aux' {a X V : C} (X' : C) [ExactPairing X X'] (k : a ⟶ V ⊗ X) :
    𝟙 a ⊗≫ a ◁ (ε_ X X')† ⊗≫ (k ▷ X' ⊗≫ V ◁ (η_ X X')† ⊗≫ 𝟙 V) ▷ X = k := by
  have h := @ExactPairing.coevaluation_evaluation'' C _ _ X' X (ExactPairing.daggerSwap X X')
  change X ◁ (ε_ X X')† ⊗≫ (η_ X X')† ▷ X = _ at h
  calc
    _ = 𝟙 a ⊗≫ (a ◁ (ε_ X X')† ≫ k ▷ (X' ⊗ X)) ⊗≫ V ◁ (η_ X X')† ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = k ⊗≫ V ◁ (X ◁ (ε_ X X')† ⊗≫ (η_ X X')† ▷ X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

end Dagger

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

variable (R) in
/-- The bend map is natural in the remainder. -/
@[reassoc]
theorem bend_comp_whiskerLeft (z : Center C) (X X' : C) {V W : C} [ExactPairing X X']
    (f : z.1 ⟶ X ⊗ V) (q : V ⟶ W) :
    bend R z X X' W (f ≫ X ◁ q) = bend R z X X' V f ≫ q ▷ X := by
  simp only [bend, LinearMap.coe_mk, AddHom.coe_mk, bendLeft_comp_whiskerLeft]
  monoidal

section Equiv

variable [DaggerMonoidal C] [Linear ℂ C] [MonoidalLinear ℂ C]

/-- The bend map `L_X : Hom(a, X ⊗ V) → Hom(a, V ⊗ X)` as a linear isomorphism. The inverse bends
the strand back: with `q = (1 ⊗ R'_X†) (k ⊗ 1)` it sends `k` to
`(1 ⊗ q e_{X'}⁻¹) (R'_X ⊗ 1)`. `db: bend-equivalence` -/
noncomputable def bendEquiv (z : Center C) (X X' V : C) [ExactPairing X X'] :
    (z.1 ⟶ X ⊗ V) ≃ₗ[ℂ] (z.1 ⟶ V ⊗ X) where
  __ := bend ℂ z X X' V
  invFun k := 𝟙 z.1 ⊗≫ η_ X X' ▷ z.1 ⊗≫
    X ◁ ((z.2.β X').inv ≫ (k ▷ X' ⊗≫ V ◁ (η_ X X')† ⊗≫ 𝟙 V))
  left_inv f := by
    change 𝟙 z.1 ⊗≫ η_ X X' ▷ z.1 ⊗≫ X ◁ ((z.2.β X').inv ≫ ((𝟙 z.1 ⊗≫ z.1 ◁ (ε_ X X')† ⊗≫
      ((z.2.β X').hom ≫ bendLeft X' f) ▷ X) ▷ X' ⊗≫ V ◁ (η_ X X')† ⊗≫ 𝟙 V)) = f
    rw [bendRight_aux, Iso.inv_hom_id_assoc, coevaluation_bendLeft]
  right_inv k := by
    change 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ X X')† ⊗≫ ((z.2.β X').hom ≫ bendLeft X' _) ▷ X = k
    rw [bendLeft_coevaluation, Iso.hom_inv_id_assoc, bendRight_aux']

@[simp]
theorem coe_bendEquiv (z : Center C) (X X' V : C) [ExactPairing X X'] :
    (bendEquiv z X X' V : (z.1 ⟶ X ⊗ V) →ₗ[ℂ] (z.1 ⟶ V ⊗ X)) = bend ℂ z X X' V := rfl

@[simp]
theorem bendEquiv_apply (z : Center C) (X X' V : C) [ExactPairing X X'] (f : z.1 ⟶ X ⊗ V) :
    bendEquiv z X X' V f = bend ℂ z X X' V f := rfl

end Equiv

end Center

end CategoryTheory
