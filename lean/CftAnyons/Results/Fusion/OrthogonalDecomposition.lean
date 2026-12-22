/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FusionCategory
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Orthogonal direct sums and orthogonal decompositions into simple objects

Module `orthogonal-decomposition`. Semisimplicity gives biproducts whose projections need not be the
adjoints of the inclusions. Here they are made orthogonal.

The proof uses a polar decomposition in place of Schur's lemma and orthonormal bases. For a
monomorphism `f : X ⟶ Y` positivity gives `g : X ⟶ X` with `g ≫ g† = f ≫ f†`, and `g` is invertible
because `X ⟶ X` is finite dimensional. So `g⁻¹ ≫ f` is an isometry. This turns an isomorphism into a
unitary one, and the two inclusions of a biproduct, one after the other, into orthogonal isometries.

## Main results

* `CategoryTheory.exists_isUnitary_of_iso`: isomorphic objects are unitarily isomorphic. The module
  output `CategoryTheory.exists_isUnitary_of_simple` is the case of simple objects.
* `CategoryTheory.exists_orthogonal_biproduct`: finite orthogonal direct sums exist.
* `CategoryTheory.exists_orthogonal_decomposition`: every object is an orthogonal direct sum of
  simple objects.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- A morphism that cancels source endomorphisms against zero becomes an isometry after
precomposition with an automorphism of its source.
Auxiliary to `module: orthogonal-decomposition.unitary_iso`. -/
theorem exists_iso_comp_isometry {X Y : C} (f : X ⟶ Y)
    (hf : ∀ x : X ⟶ X, x ≫ f = 0 → x = 0) :
    ∃ h : X ≅ X, (h.hom ≫ f) ≫ (h.hom ≫ f)† = 𝟙 X := by
  obtain ⟨g, hg⟩ := DaggerPositive.exists_end_comp_dagger_eq f
  have hg₀ (x : X ⟶ X) (hx : x ≫ g = 0) : x = 0 := by
    refine hf x (DaggerCategory.comp_dagger_eq_zero_iff.1 ?_)
    calc
      (x ≫ f) ≫ (x ≫ f)† = x ≫ (f ≫ f†) ≫ x† := by simp
      _ = (x ≫ g) ≫ g† ≫ x† := by rw [← hg]; simp
      _ = 0 := by rw [hx, zero_comp]
  have hinj : Function.Injective (Linear.rightComp ℂ X g) :=
    (injective_iff_map_eq_zero _).2 hg₀
  obtain ⟨k, hk⟩ := LinearMap.injective_iff_surjective.1 hinj (𝟙 X)
  replace hk : k ≫ g = 𝟙 X := hk
  refine ⟨⟨k, g, hk, hinj ?_⟩, ?_⟩
  · simp [hk]
  · calc
      (k ≫ f) ≫ (k ≫ f)† = k ≫ (f ≫ f†) ≫ k† := by simp
      _ = (k ≫ g) ≫ (k ≫ g)† := by rw [← hg]; simp
      _ = 𝟙 X := by simp [hk]

/-- Isomorphic objects of a unitary fusion category are unitarily isomorphic. -/
theorem exists_isUnitary_of_iso {X Y : C} (i : X ≅ Y) : ∃ j : X ≅ Y, j.IsUnitary := by
  obtain ⟨h, hh⟩ := exists_iso_comp_isometry i.hom fun x hx ↦ by simpa using hx =≫ i.inv
  exact ⟨h ≪≫ i, (cancel_epi (h ≪≫ i).hom).1 (hh.trans (h ≪≫ i).hom_inv_id.symm)⟩

/-- Isomorphic simple objects of a unitary fusion category are unitarily isomorphic. Simplicity is
not needed, see `exists_isUnitary_of_iso`. `module: orthogonal-decomposition.unitary_iso` -/
theorem exists_isUnitary_of_simple {X Y : C} [Simple X] [Simple Y] (h : Nonempty (X ≅ Y)) :
    ∃ i : X ≅ Y, i.IsUnitary :=
  exists_isUnitary_of_iso h.some

/-- Binary orthogonal direct sums exist. -/
private theorem exists_orthogonal_biprod (X Y : C) :
    ∃ (B : C) (a : X ⟶ B) (b : Y ⟶ B), a ≫ a† = 𝟙 X ∧ b ≫ b† = 𝟙 Y ∧ a ≫ b† = 0 ∧
      a† ≫ a + b† ≫ b = 𝟙 B := by
  have := hasBinaryBiproducts_of_finite_biproducts C
  obtain ⟨h, hb⟩ := exists_iso_comp_isometry (biprod.inr : Y ⟶ X ⊞ Y)
    fun x hx ↦ by simpa using hx =≫ biprod.snd
  set b := h.hom ≫ biprod.inr with b_def
  -- the part of the first inclusion that is orthogonal to `b`
  set c : X ⟶ X ⊞ Y := biprod.inl - (biprod.inl ≫ b†) ≫ b with c_def
  have hcb : c ≫ b† = 0 := by
    rw [c_def, Preadditive.sub_comp, Category.assoc, hb, Category.comp_id, sub_self]
  obtain ⟨k, ha⟩ := exists_iso_comp_isometry c fun x hx ↦ by
    simpa [c_def, b_def] using hx =≫ biprod.fst
  have hab : (k.hom ≫ c) ≫ b† = 0 := by rw [Category.assoc, hcb, comp_zero]
  have hba : b ≫ (k.hom ≫ c)† = 0 := by simpa using congrArg DaggerCategory.dagger hab
  refine ⟨X ⊞ Y, k.hom ≫ c, b, ha, hb, hab, ?_⟩
  set a := k.hom ≫ c with a_def
  set e := a† ≫ a + b† ≫ b with e_def
  have hae : a ≫ e = a := by
    rw [e_def, Preadditive.comp_add, reassoc_of% ha, reassoc_of% hab, zero_comp, add_zero]
  have hbe : b ≫ e = b := by
    rw [e_def, Preadditive.comp_add, reassoc_of% hb, reassoc_of% hba, zero_comp, zero_add]
  have hce : c ≫ e = c := by
    rw [← cancel_epi k.hom, ← Category.assoc]
    exact hae
  refine biprod.hom_ext' _ _ ?_ ?_
  · have hl : (biprod.inl : X ⟶ X ⊞ Y) = c + (biprod.inl ≫ b†) ≫ b := by rw [c_def]; abel
    rw [Category.comp_id, hl, Preadditive.add_comp, hce, Category.assoc, hbe]
  · rw [Category.comp_id, ← cancel_epi h.hom, ← Category.assoc]
    exact hbe

/-- Every finite family of objects of a unitary fusion category has an orthogonal direct sum.
`module: orthogonal-decomposition.biproduct` -/
theorem exists_orthogonal_biproduct (n : ℕ) (A : Fin n → C) :
    ∃ (B : C) (v : ∀ i, A i ⟶ B), (∀ i, v i ≫ (v i)† = 𝟙 (A i)) ∧
      (∀ i j, i ≠ j → v i ≫ (v j)† = 0) ∧ ∑ i, (v i)† ≫ v i = 𝟙 B := by
  induction n with
  | zero =>
    have := hasZeroObject_of_hasFiniteBiproducts C
    open ZeroObject in
    exact ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, (isZero_zero C).eq_of_src _ _⟩
  | succ n ih =>
    obtain ⟨B', v, hv₁, hv₂, hv₃⟩ := ih fun i ↦ A i.succ
    obtain ⟨B, a, b, ha, hb, hab, hB⟩ := exists_orthogonal_biprod (A 0) B'
    have hba : b ≫ a† = 0 := by simpa using congrArg DaggerCategory.dagger hab
    refine ⟨B, Fin.cases a fun i ↦ v i ≫ b, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => exact ha
      | succ i => simp [reassoc_of% hb, hv₁]
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simp [reassoc_of% hab]
      | succ i =>
        cases j using Fin.cases with
        | zero => simp [hba]
        | succ j => simp [reassoc_of% hb, hv₂ i j fun h ↦ hij (congrArg Fin.succ h)]
    · rw [Fin.sum_univ_succ, ← hB]
      congr 1
      calc
        ∑ i, (v i ≫ b)† ≫ v i ≫ b = b† ≫ (∑ i, (v i)† ≫ v i) ≫ b := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = b† ≫ b := by rw [hv₃, Category.id_comp]

/-- Every object of a unitary fusion category is an orthogonal direct sum of simple objects.
`module: orthogonal-decomposition.decomposition` -/
theorem exists_orthogonal_decomposition (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (u : ∀ i, S i ⟶ X), (∀ i, Simple (S i)) ∧
      (∀ i, u i ≫ (u i)† = 𝟙 (S i)) ∧ (∀ i j, i ≠ j → u i ≫ (u j)† = 0) ∧
      ∑ i, (u i)† ≫ u i = 𝟙 X := by
  obtain ⟨n, S, hS, ⟨i⟩⟩ := IsSemisimpleCategory.exists_iso_biproduct_simple X
  obtain ⟨B, v, hv₁, hv₂, hv₃⟩ := exists_orthogonal_biproduct n S
  let b : Bicone S :=
    { pt := B
      π := fun i ↦ (v i)†
      ι := v
      ι_π := fun i j ↦ by
        split_ifs with h
        · subst h; simpa using hv₁ i
        · exact hv₂ i j h }
  obtain ⟨j, hj⟩ : ∃ j : B ≅ X, j.IsUnitary := exists_isUnitary_of_iso
    (biproduct.uniqueUpToIso S (isBilimitOfTotal b hv₃) ≪≫ i.symm)
  have hj' : j.hom ≫ j.hom† = 𝟙 B := by rw [hj.dagger_hom, j.hom_inv_id]
  refine ⟨n, S, fun i ↦ v i ≫ j.hom, hS, fun i ↦ ?_, fun i k hik ↦ ?_, ?_⟩
  · simp [reassoc_of% hj', hv₁]
  · simp [reassoc_of% hj', hv₂ i k hik]
  · calc
      ∑ i, (v i ≫ j.hom)† ≫ v i ≫ j.hom = j.hom† ≫ (∑ i, (v i)† ≫ v i) ≫ j.hom := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 X := by rw [hv₃, Category.id_comp, hj.dagger_hom, j.inv_hom_id]

end CategoryTheory
