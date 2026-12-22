/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CategoryTheory.HalfBraidingInverse
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Carrying a morphism through the half-braidings of two objects of the centre

Let `z = (a, e)` and `q = (b, e')` be objects of the Drinfeld centre. A morphism `f : a ⟶ b` of the
underlying category, conjugated by the half-braidings with `U`, is a morphism `a ⊗ U ⟶ b ⊗ U`. It is
natural and multiplicative in `U`, and `f` is a morphism of the centre exactly if it is `f ▷ U` for
every `U`. A line `Y` that is created together with `Z`, carries `f` and is absorbed again gives a
morphism `a ⊗ W ⟶ b ⊗ V`. Morphisms on `Y` and on `Z` slide from the creation to the absorption.

## Main definitions

* `CategoryTheory.Center.carry`: the conjugated morphism.
* `CategoryTheory.Center.slab`: the carried morphism between a creation and an absorption.

## Main results

* `CategoryTheory.Center.exists_hom_iff_carry`: the criterion for a morphism of the centre.
* `CategoryTheory.Center.carry_slab`: carrying a slab along `W` adds `W` to the line that carries.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Center

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {z q p : Center C}

/-- The morphism `f : z.1 ⟶ q.1` conjugated by the half-braidings with `U`. -/
def carry (U : C) (f : z.1 ⟶ q.1) : z.1 ⊗ U ⟶ q.1 ⊗ U :=
  (z.2.β U).hom ≫ U ◁ f ≫ (q.2.β U).inv

/-- Carrying a morphism is natural in the line. -/
@[reassoc]
theorem carry_naturality {U V : C} (k : U ⟶ V) (f : z.1 ⟶ q.1) :
    z.1 ◁ k ≫ carry V f = carry U f ≫ q.1 ◁ k := by
  simp only [carry, Category.assoc, HalfBraiding.naturality_assoc,
    ← HalfBraiding.β_inv_naturality, whisker_exchange_assoc]

/-- Carrying a morphism along `U ⊗ V` is carrying it along `V`, then along `U`. -/
theorem carry_tensor (U V : C) (f : z.1 ⟶ q.1) :
    carry (U ⊗ V) f = (α_ _ _ _).inv ≫ (z.2.β U).hom ▷ V ≫ (α_ _ _ _).hom ≫ U ◁ carry V f ≫
      (α_ _ _ _).inv ≫ (q.2.β U).inv ▷ V ≫ (α_ _ _ _).hom := by
  simp [carry, HalfBraiding.monoidal, HalfBraiding.β_inv_tensor]

/-- Carrying a morphism preserves composition. -/
theorem carry_comp (U : C) (f : z.1 ⟶ q.1) (g : q.1 ⟶ p.1) :
    carry (z := z) (q := p) U (f ≫ g) = carry U f ≫ carry U g := by
  simp [carry]

/-- A morphism of the centre passes every line unchanged. -/
theorem carry_hom (U : C) (h : z ⟶ q) : carry U h.f = h.f ▷ U := by
  rw [carry, ← Hom.comm_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A morphism of the underlying category is a morphism of the centre exactly if it passes every
line unchanged. -/
theorem exists_hom_iff_carry (f : z.1 ⟶ q.1) :
    (∃ h : z ⟶ q, h.f = f) ↔ ∀ U, carry U f = f ▷ U := by
  refine ⟨?_, fun h ↦ ⟨⟨f, fun U ↦ ?_⟩, rfl⟩⟩
  · rintro ⟨h, rfl⟩ U
    exact carry_hom U h
  · rw [← h U]; simp [carry]

variable {V W Y Y' Z Z' : C}

/-- The line `Y` is created together with `Z` by `n`, carries `f`, and is absorbed together with `Z`
by `e`. -/
def slab (f : z.1 ⟶ q.1) (n : W ⟶ Y ⊗ Z) (e : Y ⊗ Z ⟶ V) : z.1 ⊗ W ⟶ q.1 ⊗ V :=
  z.1 ◁ n ≫ (α_ _ _ _).inv ≫ carry Y f ▷ Z ≫ (α_ _ _ _).hom ≫ q.1 ◁ e

/-- A morphism on the line that carries slides from the creation to the absorption. -/
theorem slab_comp_whiskerRight (f : z.1 ⟶ q.1) (n : W ⟶ Y ⊗ Z) (k : Y ⟶ Y') (e : Y' ⊗ Z ⟶ V) :
    slab f (n ≫ k ▷ Z) e = slab f n (k ▷ Z ≫ e) := by
  calc
    _ = z.1 ◁ n ≫ (α_ _ _ _).inv ≫ (z.1 ◁ k ≫ carry Y' f) ▷ Z ≫ (α_ _ _ _).hom ≫ q.1 ◁ e := by
      simp [slab]
    _ = _ := by rw [carry_naturality]; simp [slab]

/-- A morphism on the other line slides from the creation to the absorption. -/
theorem slab_comp_whiskerLeft (f : z.1 ⟶ q.1) (n : W ⟶ Y ⊗ Z) (k : Z ⟶ Z') (e : Y ⊗ Z' ⟶ V) :
    slab f (n ≫ Y ◁ k) e = slab f n (Y ◁ k ≫ e) := by
  calc
    _ = z.1 ◁ n ≫ (α_ _ _ _).inv ≫ ((z.1 ⊗ Y) ◁ k ≫ carry Y f ▷ Z') ≫ (α_ _ _ _).hom ≫
          q.1 ◁ e := by simp [slab]
    _ = _ := by rw [whisker_exchange]; simp [slab]

/-- Morphisms before the creation and after the absorption leave the slab. -/
theorem slab_comp_comp (f : z.1 ⟶ q.1) {V' W' : C} (m : W' ⟶ W) (n : W ⟶ Y ⊗ Z) (e : Y ⊗ Z ⟶ V)
    (l : V ⟶ V') : slab f (m ≫ n) (e ≫ l) = z.1 ◁ m ≫ slab f n e ≫ q.1 ◁ l := by
  simp [slab]

/-- Carrying a slab along `W` adds `W` to the line that carries. -/
theorem carry_slab (W : C) (f : z.1 ⟶ q.1) (n : 𝟙_ C ⟶ Y ⊗ Z) (e : Y ⊗ Z ⟶ 𝟙_ C) :
    carry W ((ρ_ _).inv ≫ slab f n e ≫ (ρ_ _).hom) =
      slab f ((ρ_ W).inv ≫ W ◁ n ≫ (α_ _ _ _).inv) ((α_ _ _ _).hom ≫ W ◁ e ≫ (ρ_ W).hom) := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((z.1 ⊗ W) ◁ n ≫ (z.2.β W).hom ▷ (Y ⊗ Z)) ⊗≫ W ◁ carry Y f ▷ Z ⊗≫
          ((q.2.β W).inv ▷ (Y ⊗ Z) ≫ (q.1 ⊗ W) ◁ e) ⊗≫ 𝟙 _ := by
      rw [slab, carry_tensor]; monoidal
    _ = (z.2.β W).hom ≫ W ◁ ((ρ_ _).inv ≫ slab f n e ≫ (ρ_ _).hom) ≫ (q.2.β W).inv := by
      rw [whisker_exchange (z.2.β W).hom n, ← whisker_exchange (q.2.β W).inv e, slab]; monoidal

/-- A slab next to `W` is a slab whose second line is tensored with `W`. -/
theorem slab_whiskerRight (W : C) (f : z.1 ⟶ q.1) (n : 𝟙_ C ⟶ Y ⊗ Z) (e : Y ⊗ Z ⟶ 𝟙_ C) :
    ((ρ_ _).inv ≫ slab f n e ≫ (ρ_ _).hom) ▷ W =
      slab f ((λ_ W).inv ≫ n ▷ W ≫ (α_ _ _ _).hom) ((α_ _ _ _).inv ≫ e ▷ W ≫ (λ_ W).hom) := by
  simp only [slab]; monoidal

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- Carrying a morphism is additive. -/
theorem carry_sum {ι : Type*} (s : Finset ι) (U : C) (f : ι → (z.1 ⟶ q.1)) :
    carry U (∑ i ∈ s, f i) = ∑ i ∈ s, carry U (f i) := by
  simp [carry, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]

/-- A slab is additive in the absorption. -/
theorem slab_sum_right {ι : Type*} (s : Finset ι) (f : z.1 ⟶ q.1) (n : W ⟶ Y ⊗ Z)
    (e : ι → (Y ⊗ Z ⟶ V)) : slab f n (∑ i ∈ s, e i) = ∑ i ∈ s, slab f n (e i) := by
  simp [slab, whiskerLeft_sum, Preadditive.comp_sum]

/-- A decomposition of the identity of the line that carries decomposes the slab. -/
theorem slab_eq_sum {ι : Type*} [Fintype ι] {A : ι → C} {x : ∀ i, Y ⟶ A i} {y : ∀ i, A i ⟶ Y}
    (h : ∑ i, x i ≫ y i = 𝟙 Y) (f : z.1 ⟶ q.1) (n : W ⟶ Y ⊗ Z) (e : Y ⊗ Z ⟶ V) :
    slab f n e = ∑ i, slab f (n ≫ x i ▷ Z) (y i ▷ Z ≫ e) := by
  simp only [slab_comp_whiskerRight, ← slab_sum_right, ← comp_whiskerRight_assoc,
    ← Preadditive.sum_comp, ← sum_whiskerRight, h, id_whiskerRight, Category.id_comp]

variable {R : Type w} [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- Carrying a morphism commutes with scalars. -/
theorem carry_smul (U : C) (r : R) (f : z.1 ⟶ q.1) : carry U (r • f) = r • carry U f := by
  simp [carry]

/-- A slab commutes with scalars in the absorption. -/
theorem slab_smul_right (f : z.1 ⟶ q.1) (n : W ⟶ Y ⊗ Z) (r : R) (e : Y ⊗ Z ⟶ V) :
    slab f n (r • e) = r • slab f n e := by
  simp [slab]

end Linear

end CategoryTheory.Center
