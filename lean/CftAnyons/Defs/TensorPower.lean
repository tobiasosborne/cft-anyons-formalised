/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Monoidal
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tensor powers of an object

The tensor powers of an object of a monoidal category are nested to the right, so that
`Y^(n+1) = Y ⊗ Y^n` by definition. The regrouping `Y^m ⊗ Y^n ≅ Y^M` for `m + n = M` is defined by
recursion on `m`. The equation `m + n = M` lets callers choose the target exponent directly.

## Main definitions

* `CategoryTheory.tensorPow`: the tensor power.
* `CategoryTheory.tensorPowIso`: the regrouping of a product of two powers.

## Main results

* `CategoryTheory.tensorPowIso_isUnitary`: the regrouping is unitary in a dagger monoidal category.
* `CategoryTheory.tensorPowIso_zero_right`, `tensorPowIso_assoc`: it is unital and associative.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor power of an object, with `Y^0` the unit and `Y^(n+1) = Y ⊗ Y^n`.
`db: tensor-power` -/
def tensorPow (Y : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => Y ⊗ tensorPow Y n

/-- The zeroth tensor power is the unit object. `db: tensor-power` -/
theorem tensorPow_zero (Y : C) : tensorPow Y 0 = 𝟙_ C := rfl

/-- The successor tensor power adds a factor on the left. `db: tensor-power` -/
theorem tensorPow_succ (Y : C) (n : ℕ) : tensorPow Y (n + 1) = (Y ⊗ tensorPow Y n) := rfl

/-- The regrouping `Y^m ⊗ Y^n ≅ Y^M` for `m + n = M`, composed of associators and unitors.
`db: tensor-power-iso` -/
def tensorPowIso (Y : C) {m n M : ℕ} (h : m + n = M) :
    tensorPow Y m ⊗ tensorPow Y n ≅ tensorPow Y M :=
  match m, M, h with
  | 0, _, h => λ_ _ ≪≫ eqToIso (congrArg (tensorPow Y) ((Nat.zero_add n).symm.trans h))
  | m + 1, 0, h => absurd h (by lia)
  | m + 1, M + 1, h =>
    α_ Y (tensorPow Y m) (tensorPow Y n) ≪≫ whiskerLeftIso Y (tensorPowIso Y (by lia : m + n = M))

/-- Regrouping with the unit on the left is the left unitor. `db: tensor-power-iso` -/
@[simp]
theorem tensorPowIso_zero (Y : C) {n : ℕ} (h : 0 + n = n) :
    tensorPowIso Y h = λ_ (tensorPow Y n) := by
  rw [tensorPowIso]
  exact Iso.trans_refl _

/-- Regrouping at a successor uses the associator and then regroups the remaining factors.
`db: tensor-power-iso` -/
theorem tensorPowIso_succ (Y : C) {m n M : ℕ} (h : m + 1 + n = M + 1) (h' : m + n = M) :
    tensorPowIso Y h =
      α_ Y (tensorPow Y m) (tensorPow Y n) ≪≫ whiskerLeftIso Y (tensorPowIso Y h') := rfl

/-- The morphism underlying the successor step of the regrouping. `db: tensor-power-iso` -/
theorem tensorPowIso_succ_hom (Y : C) {m n M : ℕ} (h : m + 1 + n = M + 1) (h' : m + n = M) :
    (tensorPowIso Y h).hom =
      (α_ Y (tensorPow Y m) (tensorPow Y n)).hom ≫ Y ◁ (tensorPowIso Y h').hom := rfl

/-- Regrouping with the unit on the right is the right unitor. `db: tensor-power-iso` -/
theorem tensorPowIso_zero_right (Y : C) {m : ℕ} (h : m + 0 = m) :
    (tensorPowIso Y h).hom = (ρ_ (tensorPow Y m)).hom := by
  induction m with
  | zero => rw [tensorPowIso_zero]; exact (by monoidal : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom)
  | succ m ih =>
    rw [tensorPowIso_succ_hom Y h rfl, ih]
    exact (rightUnitor_tensor_hom Y (tensorPow Y m)).symm

/-- Regrouping is associative. `db: tensor-power-iso` -/
theorem tensorPowIso_assoc (Y : C) {i j l p q M : ℕ} (hp : i + j = p) (hpl : p + l = M)
    (hq : j + l = q) (hiq : i + q = M) :
    (tensorPowIso Y hp).hom ▷ tensorPow Y l ≫ (tensorPowIso Y hpl).hom =
      (α_ _ _ _).hom ≫ tensorPow Y i ◁ (tensorPowIso Y hq).hom ≫ (tensorPowIso Y hiq).hom := by
  induction i generalizing p M with
  | zero =>
    obtain rfl : j = p := by lia
    obtain rfl : q = M := by lia
    obtain rfl : hpl = hq := rfl
    simp only [tensorPowIso_zero]
    change (λ_ (tensorPow Y j)).hom ▷ tensorPow Y l ≫ (tensorPowIso Y hpl).hom =
      (α_ (𝟙_ C) _ _).hom ≫ 𝟙_ C ◁ (tensorPowIso Y hpl).hom ≫ (λ_ _).hom
    simp
  | succ i ih =>
    obtain ⟨p, rfl⟩ : ∃ k, p = k + 1 := ⟨i + j, by lia⟩
    obtain ⟨M, rfl⟩ : ∃ k, M = k + 1 := ⟨p + l, by lia⟩
    have hp' : i + j = p := by lia
    have hpl' : p + l = M := by lia
    have hiq' : i + q = M := by lia
    rw [tensorPowIso_succ_hom Y hp hp', tensorPowIso_succ_hom Y hpl hpl',
      tensorPowIso_succ_hom Y hiq hiq']
    calc
      _ = ((α_ _ _ _).hom ≫ Y ◁ (tensorPowIso Y hp').hom) ▷ tensorPow Y l ≫
            (α_ _ _ _).hom ≫ Y ◁ (tensorPowIso Y hpl').hom := rfl
      _ = (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
            Y ◁ ((tensorPowIso Y hp').hom ▷ tensorPow Y l ≫ (tensorPowIso Y hpl').hom) := by
        simp
      _ = (α_ (Y ⊗ tensorPow Y i) _ _).hom ≫ (Y ⊗ tensorPow Y i) ◁ (tensorPowIso Y hq).hom ≫
            (α_ _ _ _).hom ≫ Y ◁ (tensorPowIso Y hiq').hom := by
        rw [ih hp' hpl' hiq']; simp
      _ = _ := rfl

section Dagger

variable [DaggerCategory C] [DaggerMonoidal C]

/-- The regrouping of tensor powers is unitary. `db: tensor-power-iso` -/
theorem tensorPowIso_isUnitary (Y : C) {m n M : ℕ} (h : m + n = M) :
    (tensorPowIso Y h).IsUnitary := by
  induction m generalizing M with
  | zero =>
    obtain rfl : n = M := by lia
    rw [tensorPowIso_zero]
    exact DaggerMonoidal.leftUnitor_isUnitary _
  | succ m ih =>
    obtain ⟨M, rfl⟩ : ∃ k, M = k + 1 := ⟨m + n, by lia⟩
    have h' : m + n = M := by lia
    rw [tensorPowIso_succ Y h h']
    exact (DaggerMonoidal.associator_isUnitary _ _ _).trans ((ih h').whiskerLeft Y)

end Dagger

end CategoryTheory
