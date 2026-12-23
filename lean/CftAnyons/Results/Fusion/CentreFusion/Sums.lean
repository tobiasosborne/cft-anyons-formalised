/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CategoryTheory.HalfBraidingOfSplit
public import CftAnyons.Results.Fusion.OrthogonalDecomposition
public import CftAnyons.Defs.UnitaryCentre

/-!
# Projections split and sums exist in the unitary centre

Module `centre-semisimple`. A projection of the unitary centre splits in the category, and the
half-braiding restricts to the summand. The orthogonal sum of objects with unitary half-braidings
has the sum of the half-braidings.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open Limits MonoidalCategory
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Let `a i : Y ⟶ A i` be the components of an orthogonal decomposition of the identity of `Y`
whose matrix `(a i)† ≫ a j` commutes with the half-braidings of the objects `A i`. Then `Y` has a
unitary half-braiding, the sum of the compressed half-braidings, for which every `a i` is a morphism
of the centre. -/
private theorem exists_halfBraiding {ι : Type*} [Fintype ι]
    (A : ι → (isUnitary C).FullSubcategory) {Y : C} (a : ∀ i, Y ⟶ (A i).obj.1)
    (ha : ∑ i, a i ≫ (a i)† = 𝟙 Y)
    (hc : ∀ i j W, ((a i)† ≫ a j) ▷ W ≫ ((A j).obj.2.β W).hom =
      ((A i).obj.2.β W).hom ≫ W ◁ ((a i)† ≫ a j)) :
    ∃ (B : (isUnitary C).FullSubcategory) (h : B.obj.1 = Y) (b : ∀ i, B ⟶ A i),
      ∀ i, (b i).hom.f = eqToHom h ≫ a i := by
  let e (W : C) : Y ⊗ W ⟶ W ⊗ Y := ∑ i, a i ▷ W ≫ ((A i).obj.2.β W).hom ≫ W ◁ (a i)†
  -- the maps `a j` and their adjoints intertwine `e` with the given half-braidings
  have e_comp (W : C) (j : ι) : e W ≫ W ◁ a j = a j ▷ W ≫ ((A j).obj.2.β W).hom := by
    calc
      _ = ∑ i, (a i ≫ (a i)†) ▷ W ≫ a j ▷ W ≫ ((A j).obj.2.β W).hom := by
        simp only [e, Preadditive.sum_comp, Category.assoc, ← whiskerLeft_comp, ← hc]
        simp only [comp_whiskerRight, Category.assoc]
      _ = _ := by
        rw [← Preadditive.sum_comp, ← sum_whiskerRight, ha, id_whiskerRight, Category.id_comp]
  have comp_e (W : C) (j : ι) : (a j)† ▷ W ≫ e W = ((A j).obj.2.β W).hom ≫ W ◁ (a j)† := by
    calc
      _ = ∑ i, ((A j).obj.2.β W).hom ≫ W ◁ (a j)† ≫ W ◁ (a i ≫ (a i)†) := by
        simp only [e, Preadditive.comp_sum, ← comp_whiskerRight_assoc, reassoc_of% hc]
        simp only [whiskerLeft_comp, Category.assoc]
      _ = _ := by
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← whiskerLeft_sum, ha, whiskerLeft_id,
          Category.comp_id]
  have natural {U V : C} (f : U ⟶ V) : Y ◁ f ≫ e V = e U ≫ f ▷ Y := by
    simp only [e, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, whisker_exchange,
      whisker_exchange_assoc, HalfBraiding.naturality_assoc]
  have monoidal (U V : C) : e (U ⊗ V) = (α_ Y U V).inv ≫ e U ▷ V ≫ (α_ U Y V).hom ≫
      U ◁ e V ≫ (α_ U V Y).inv := by
    have h (i : ι) : e U ▷ V ≫ (α_ U Y V).hom ≫ U ◁ a i ▷ V =
        (a i ▷ U) ▷ V ≫ ((A i).obj.2.β U).hom ▷ V ≫ (α_ _ _ _).hom := by
      rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, e_comp,
        comp_whiskerRight_assoc]
    conv_rhs => rw [show e V = ∑ i, a i ▷ V ≫ ((A i).obj.2.β V).hom ≫ V ◁ (a i)† from rfl]
    simp only [whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp, whiskerLeft_comp,
      Category.assoc, reassoc_of% h]
    simp [e]
  have isometry (W : C) : (e W)† ≫ e W = 𝟙 (W ⊗ Y) := by
    calc
      _ = ∑ i, W ◁ a i ≫ ((A i).obj.2.β W).inv ≫ (a i)† ▷ W ≫ e W := by
        simp [e, Preadditive.sum_comp, ((A _).property W).dagger_hom]
      _ = 𝟙 _ := by
        simp only [comp_e, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, ← whiskerLeft_sum, ha,
          whiskerLeft_id]
  have (W : C) : Nonempty (HasLeftDual W) := IsFusionCategory.nonempty_hasLeftDual W
  obtain ⟨b, hb, hb'⟩ := HalfBraiding.exists_of_comp_eq_id e natural monoidal _ isometry
  refine ⟨⟨⟨Y, b⟩, fun W ↦ by rw [Iso.IsUnitary, hb, hb']⟩, rfl,
    fun i ↦ ObjectProperty.homMk ⟨a i, fun W ↦ ?_⟩, fun i ↦ (Category.id_comp _).symm⟩
  rw [hb, e_comp]

/-- A projection of a unitary fusion category is the range projection of an isometry, the normalised
kernel of its complement. -/
private theorem exists_isometry_of_projection_base {X : C} (q : X ⟶ X) (hq : q ≫ q = q)
    (hq' : q† = q) : ∃ (K : C) (v : K ⟶ X), v ≫ v† = 𝟙 K ∧ v† ≫ v = q := by
  obtain ⟨h, hv⟩ := exists_iso_comp_isometry (kernel.ι (𝟙 X - q)) fun x hx ↦ zero_of_comp_mono _ hx
  refine ⟨_, h.hom ≫ kernel.ι (𝟙 X - q), hv, ?_⟩
  set v := h.hom ≫ kernel.ι (𝟙 X - q) with v_def
  have hvq : v ≫ q = v := by
    have : v ≫ (𝟙 X - q) = 0 := by rw [v_def, Category.assoc, kernel.condition, comp_zero]
    rwa [Preadditive.comp_sub, Category.comp_id, sub_eq_zero, eq_comm] at this
  have hqv : q ≫ v† = v† := by simpa [hq'] using congrArg DaggerCategory.dagger hvq
  obtain ⟨l, hl⟩ : ∃ l, l ≫ v = q :=
    ⟨kernel.lift (𝟙 X - q) q (by simp [Preadditive.comp_sub, hq]) ≫ h.inv, by simp [v_def]⟩
  calc
    v† ≫ v = q ≫ v† ≫ v := by rw [reassoc_of% hqv]
    _ = l ≫ (v ≫ v†) ≫ v := by simp only [Category.assoc, reassoc_of% hl]
    _ = q := by rw [hv, Category.id_comp, hl]

/-- A projection of the unitary centre is the range projection of an isometry of the centre. -/
theorem exists_isometry_of_projection {z : (isUnitary C).FullSubcategory} (p : z ⟶ z)
    (hp : p ≫ p = p) (hp' : p† = p) :
    ∃ (w : (isUnitary C).FullSubcategory) (v : w ⟶ z), v ≫ v† = 𝟙 w ∧ v† ≫ v = p := by
  obtain ⟨K, v, hv, hvv⟩ := exists_isometry_of_projection_base p.hom.f
    (congrArg (fun f ↦ f.hom.f) hp) (congrArg (fun f ↦ f.hom.f) hp')
  obtain ⟨w, rfl, b, hb⟩ := exists_halfBraiding (fun _ : Unit ↦ z) (fun _ ↦ v) (by simpa using hv)
    fun _ _ W ↦ by rw [hvv]; exact p.hom.comm W
  have hb : (b ()).hom.f = v := by simpa using hb ()
  refine ⟨w, b (), ?_, ?_⟩
  · ext
    change (b ()).hom.f ≫ (b ()).hom.f† = 𝟙 _
    rw [hb, hv]
  · ext
    change (b ()).hom.f† ≫ (b ()).hom.f = p.hom.f
    rw [hb, hvv]

/-- Finitely many objects of the unitary centre have an orthogonal sum. -/
theorem exists_orthogonal_sum (n : ℕ) (A : Fin n → (isUnitary C).FullSubcategory) :
    ∃ (B : (isUnitary C).FullSubcategory) (v : ∀ i, A i ⟶ B), (∀ i, v i ≫ (v i)† = 𝟙 (A i)) ∧
      (∀ i j, i ≠ j → v i ≫ (v j)† = 0) ∧ ∑ i, (v i)† ≫ v i = 𝟙 B := by
  obtain ⟨Y, u, hu, hu', hu₁⟩ := exists_orthogonal_biproduct n fun i ↦ (A i).obj.1
  obtain ⟨B, rfl, b, hb⟩ := exists_halfBraiding A (fun i ↦ (u i)†) (by simpa using hu₁)
    fun i j W ↦ by
      rw [DaggerCategory.dagger_dagger]
      by_cases hij : i = j
      · subst hij; simp [hu]
      · simp [hu' i j hij]
  have hb (i : Fin n) : (b i).hom.f = (u i)† := by simpa using hb i
  refine ⟨B, fun i ↦ (b i)†, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · ext
    change (b i).hom.f† ≫ (b i).hom.f†† = 𝟙 _
    simp [hb, hu]
  · ext
    change (b i).hom.f† ≫ (b j).hom.f†† = 0
    simp [hb, hu' i j hij]
  · ext
    refine (((isUnitary C).ι ⋙ Center.forget C).map_sum _ _).trans ?_
    change ∑ i, (b i).hom.f†† ≫ (b i).hom.f† = 𝟙 _
    simpa [hb] using hu₁

end CategoryTheory.Center
