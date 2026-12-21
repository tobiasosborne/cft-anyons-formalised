/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FusionCategory
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Results.Fusion.OrthogonalDecomposition
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Unitary extension of orthonormal families of unit copies
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits MonoidalCategory
open scoped BigOperators ComplexOrder DaggerCategory InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The coefficient of `g ≫ f†` in the identity of the simple unit defines an inner product. -/
private theorem exists_unitHom_core (X : C) :
    ∃ core : InnerProductSpace.Core ℂ (𝟙_ C ⟶ X),
      ∀ f g, core.inner f g • 𝟙 (𝟙_ C) = g ≫ f† := by
  let e : ℂ ≃ₗ[ℂ] (𝟙_ C ⟶ 𝟙_ C) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ _ (𝟙 (𝟙_ C)))
      ⟨smul_left_injective ℂ (id_ne_zero (𝟙_ C)), endomorphism_simple_eq_smul_id ℂ⟩
  have he (z : ℂ) : e z = z • 𝟙 (𝟙_ C) := rfl
  have hscalar (a : 𝟙_ C ⟶ 𝟙_ C) : e.symm a • 𝟙 (𝟙_ C) = a := e.apply_symm_apply a
  have hdagger (a : 𝟙_ C ⟶ 𝟙_ C) : star (e.symm a) = e.symm (a†) := by
    apply e.injective
    rw [he, e.apply_symm_apply]
    simpa using congrArg DaggerCategory.dagger (hscalar a)
  refine ⟨{ inner := fun f g ↦ e.symm (g ≫ f†)
            conj_inner_symm := fun f g ↦ by
              change star (e.symm (f ≫ g†)) = e.symm (g ≫ f†)
              rw [hdagger]
              simp
            re_inner_nonneg := fun f ↦ ?_
            add_left := fun f g k ↦ by simp
            smul_left := fun f g z ↦ by simp
            definite := fun f hf ↦ ?_ }, fun f g ↦ hscalar (g ≫ f†)⟩
  · obtain ⟨a, ha⟩ := DaggerPositive.exists_end_comp_dagger_eq f
    change 0 ≤ (e.symm (f ≫ f†)).re
    rw [← ha, ← hscalar a]
    have h : 0 ≤ star (e.symm a) * e.symm a := star_mul_self_nonneg _
    have hid : e.symm (𝟙 (𝟙_ C)) = 1 := by
      simpa only [he, one_smul] using e.symm_apply_apply 1
    simpa [hid, mul_comm] using (Complex.nonneg_iff.mp h).1
  · apply DaggerCategory.comp_dagger_eq_zero_iff.mp
    rw [← hscalar (f ≫ f†), hf, zero_smul]

private theorem exists_basis_extending_fin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {k : ℕ} {a : Fin k → H}
    (ha : Orthonormal ℂ a) {d : ℕ} (hd : Module.finrank ℂ H = d) (hk : k ≤ d) :
    ∃ b : OrthonormalBasis (Fin d) ℂ H, ∀ j, b (Fin.castLE hk j) = a j := by
  classical
  let s : Set (Fin d) := {i | i.val < k}
  let f (i : Fin d) : H := if h : i.val < k then a ⟨i.val, h⟩ else 0
  have hrestrict : Orthonormal ℂ (s.domRestrict f) := by
    let j (i : s) : Fin k := ⟨i.val.val, i.property⟩
    have hj : Function.Injective j := fun i i' h ↦
      Subtype.ext (Fin.ext (congrArg (fun x : Fin k ↦ x.val) h))
    convert ha.comp j hj using 1
    ext i
    exact dite_eq_left i.property
  obtain ⟨b, hb⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simpa using hd) hrestrict
  exact ⟨b, fun j ↦ (hb _ j.isLt).trans (dite_eq_left j.isLt)⟩

private theorem eq_of_comp_simple {X : C} {a b : X ⟶ X}
    (h : ∀ (s : C), Simple s → ∀ g : s ⟶ X, g ≫ a = g ≫ b) : a = b := by
  obtain ⟨n, S, i, hS, _, _, hi⟩ := exists_orthogonal_decomposition X
  calc
    a = (∑ j, (i j)† ≫ i j) ≫ a := by rw [hi, Category.id_comp]
    _ = (∑ j, (i j)† ≫ i j) ≫ b := by
      simp only [Preadditive.sum_comp, Category.assoc, h (S _) (hS _) (i _)]
    _ = b := by rw [hi, Category.id_comp]

/-- A unitary carrying one orthonormal family of unit copies to another and fixing maps from
all other simples. `module: unit-isotypic-unitary.extend` -/
theorem exists_isUnitary_comp_unitCopies
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {X : C} {k : ℕ}
    (v w : Fin k → (𝟙_ C ⟶ X)) (hv : IsUnitCopies v) (hw : IsUnitCopies w) :
    ∃ U : X ≅ X, U.IsUnitary ∧ (∀ b, v b ≫ U.hom = w b) ∧
      ∀ (s : C), Simple s → ¬ Nonempty (s ≅ 𝟙_ C) → ∀ g : s ⟶ X, g ≫ U.hom = g := by
  classical
  obtain ⟨core, hcore⟩ := exists_unitHom_core X
  let H := 𝟙_ C ⟶ X
  let : NormedAddCommGroup H := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ H := InnerProductSpace.ofCore core.toCore
  have inner_comp (f g : H) : ⟪f, g⟫_ℂ • 𝟙 (𝟙_ C) = g ≫ f† := hcore f g
  have orthonormal (a : Fin k → H) (ha : IsUnitCopies a) : Orthonormal ℂ a := by
    rw [orthonormal_iff_ite]
    intro i j
    apply smul_left_injective ℂ (id_ne_zero (𝟙_ C))
    dsimp only
    rw [inner_comp]
    split_ifs with h
    · subst j
      simpa using ha.1 i
    · simpa using ha.2 j i (Ne.symm h)
  let d := Module.finrank ℂ H
  have hk : k ≤ d := by
    simpa using (orthonormal v hv).linearIndependent.fintype_card_le_finrank
  obtain ⟨e, he⟩ := exists_basis_extending_fin (orthonormal v hv) (d := d) rfl hk
  obtain ⟨h, hh⟩ := exists_basis_extending_fin (orthonormal w hw) (d := d) rfl hk
  let mat (a b : OrthonormalBasis (Fin d) ℂ H) : X ⟶ X := ∑ i, (a i)† ≫ b i
  have comp_mat (a b : OrthonormalBasis (Fin d) ℂ H) (f : H) :
      f ≫ mat a b = ∑ i, ⟪a i, f⟫_ℂ • b i := by
    simp only [mat, Preadditive.comp_sum, ← Category.assoc, ← inner_comp, Linear.smul_comp,
      Category.id_comp]
  have comp_mat_basis (a b : OrthonormalBasis (Fin d) ℂ H) (j : Fin d) :
      a j ≫ mat a b = b j := by
    rw [comp_mat]
    simp [(orthonormal_iff_ite.mp a.orthonormal)]
  have comp_mat_other (a b : OrthonormalBasis (Fin d) ℂ H) {s : C} [Simple s]
      (hs : ¬ Nonempty (s ≅ 𝟙_ C)) (g : s ⟶ X) : g ≫ mat a b = 0 := by
    have zero_to_unit (i : Fin d) : g ≫ (a i)† = 0 := by
      by_contra hn
      have := isIso_of_hom_simple hn
      exact hs ⟨asIso (g ≫ (a i)†)⟩
    simp only [mat, Preadditive.comp_sum, ← Category.assoc, zero_to_unit, zero_comp,
      Finset.sum_const_zero]
  let Q : X ⟶ X := 𝟙 X - mat e e
  have comp_Q (f : H) : f ≫ Q = 0 := by
    simp only [Q, Preadditive.comp_sub, Category.comp_id, comp_mat, e.sum_repr', sub_self]
  have dagger_mat (a b : OrthonormalBasis (Fin d) ℂ H) : (mat a b)† = mat b a := by
    simp [mat]
  let T (a b : OrthonormalBasis (Fin d) ℂ H) : X ⟶ X := mat a b + Q
  have comp_T_other (a b : OrthonormalBasis (Fin d) ℂ H) {s : C} [Simple s]
      (hs : ¬ Nonempty (s ≅ 𝟙_ C)) (g : s ⟶ X) : g ≫ T a b = g := by
    simp [T, Q, comp_mat_other a b hs g, comp_mat_other e e hs g]
  have comp_T (a b : OrthonormalBasis (Fin d) ℂ H) (f : H) : f ≫ T a b = f ≫ mat a b := by
    simp only [T, Preadditive.comp_add, comp_Q, add_zero]
  have comp_T_inv (a b : OrthonormalBasis (Fin d) ℂ H) : T a b ≫ T b a = 𝟙 X := by
    apply eq_of_comp_simple
    intro s hs g
    by_cases hunit : Nonempty (s ≅ 𝟙_ C)
    · let j := hunit.some
      apply (cancel_epi j.inv).mp
      have hcomp (f : H) : f ≫ T a b ≫ T b a = f := by
        rw [← Category.assoc, comp_T a b f, comp_mat]
        rw [Preadditive.sum_comp]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (a.sum_repr' f)
        calc
          _ = ⟪a i, f⟫_ℂ • (b i ≫ T b a) := Linear.smul_comp _ _ _ _ _ _
          _ = _ := by rw [comp_T b a (b i), comp_mat_basis]
      simpa only [Category.assoc, Category.comp_id] using hcomp (j.inv ≫ g)
    · rw [← Category.assoc, comp_T_other a b hunit, comp_T_other b a hunit, Category.comp_id]
  refine ⟨⟨T e h, T h e, comp_T_inv e h, comp_T_inv h e⟩, ?_, ?_, ?_⟩
  · change (T e h)† = T h e
    simp [T, Q, dagger_mat]
  · intro j
    rw [← he j, ← hh j, comp_T, comp_mat_basis]
  · exact fun s _ hs g ↦ comp_T_other e h hs g

end CategoryTheory
