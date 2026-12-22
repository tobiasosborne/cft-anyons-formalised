/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.UnitWord
public import CftAnyons.Results.Carrier.NeutralRingSchedule
public import CftAnyons.Results.Carrier.UnitIsotypicUnitary
public import CftAnyons.Results.Fusion.InsertionIsometry

/-! # The unitary of a child pair

A unitary of the sites of two children carries the copies of the unit of the parent, with the
vacancies inserted, to prescribed combinations of the pairs of copies of the children. -/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.DaggerCategory

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- Composition with an isometry preserves orthonormal copies of the unit. -/
private theorem isUnitCopies_comp {X Z : C} {ι : Type*} {b : ι → (𝟙_ C ⟶ X)} (hb : IsUnitCopies b)
    {F : X ⟶ Z} (hF : F ≫ F† = 𝟙 _) : IsUnitCopies fun j ↦ b j ≫ F := by
  have key (j k : ι) : (b j ≫ F) ≫ (b k ≫ F)† = b j ≫ (b k)† := by
    rw [DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hF]
  exact ⟨fun j ↦ (key j j).trans (hb.1 j), fun j k h ↦ (key j k).trans (hb.2 j k h)⟩

/-- The product of two combinations of orthonormal copies of the unit. -/
private theorem sum_smul_comp_dagger {X : C} {κ : Type*} [Fintype κ] {e : κ → (𝟙_ C ⟶ X)}
    (he : IsUnitCopies e) (A B : κ → ℂ) :
    (∑ k, A k • e k) ≫ (∑ k, B k • e k)† = (∑ k, starRingEnd ℂ (B k) * A k) • 𝟙 (𝟙_ C) := by
  classical
  have h (j k : κ) : e j ≫ (e k)† = if j = k then 𝟙 (𝟙_ C) else 0 := by
    split_ifs with hjk
    · rw [hjk, he.1]
    · exact he.2 j k hjk
  simp [DaggerCategory.dagger_sum, Preadditive.sum_comp, Preadditive.comp_sum, h, Finset.sum_smul,
    smul_smul, mul_comm]

/-- Combinations of orthonormal copies with a product of two matrices with orthonormal columns are
orthonormal copies. -/
private theorem isUnitCopies_sum {X : C} {α β κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq α] [DecidableEq β] {e : κ₁ × κ₂ → (𝟙_ C ⟶ X)} (he : IsUnitCopies e)
    {P : α → κ₁ → ℂ} (hP : ∀ a a', ∑ x, starRingEnd ℂ (P a x) * P a' x = if a = a' then 1 else 0)
    {μ : β → κ₂ → ℂ} (hμ : ∀ r r', ∑ x, starRingEnd ℂ (μ r x) * μ r' x = if r = r' then 1 else 0) :
    IsUnitCopies fun b : α × β ↦ ∑ k, (P b.1 k.1 * μ b.2 k.2) • e k := by
  have key (b c : α × β) : (∑ k, (P b.1 k.1 * μ b.2 k.2) • e k) ≫
      (∑ k, (P c.1 k.1 * μ c.2 k.2) • e k)† =
        ((if c.1 = b.1 then 1 else 0) * (if c.2 = b.2 then 1 else 0) : ℂ) • 𝟙 (𝟙_ C) := by
    rw [sum_smul_comp_dagger he, ← hP, ← hμ, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_mul]; ring
  refine ⟨fun b ↦ by simpa using key b b, fun b c h ↦ (key b c).trans ?_⟩
  by_cases h₁ : c.1 = b.1
  · have h₂ : c.2 ≠ b.2 := fun h₂ ↦ h (Prod.ext h₁.symm h₂.symm)
    simp [h₂]
  · simp [h₁]

/-- A unitary carries one finite family of orthonormal copies of the unit to another one. -/
private theorem exists_unitary_comp {X : C} {ι : Type*} [Finite ι] {v w : ι → (𝟙_ C ⟶ X)}
    (hv : IsUnitCopies v) (hw : IsUnitCopies w) :
    ∃ U : X ⟶ X, U ≫ U† = 𝟙 _ ∧ U† ≫ U = 𝟙 _ ∧ ∀ b, v b ≫ U = w b := by
  have := Fintype.ofFinite ι
  let σ := Fintype.equivFin ι
  have h {f : ι → (𝟙_ C ⟶ X)} (hf : IsUnitCopies f) : IsUnitCopies (f ∘ σ.symm) :=
    ⟨fun b ↦ hf.1 _, fun b c hbc ↦ hf.2 _ _ (σ.symm.injective.ne hbc)⟩
  obtain ⟨U, hU, hUv, -⟩ := exists_isUnitary_comp_unitCopies _ _ (h hv) (h hw)
  refine ⟨U.hom, ?_, ?_, fun b ↦ by simpa using hUv (σ b)⟩
  · rw [hU.dagger_hom, U.hom_inv_id]
  · rw [hU.dagger_hom, U.inv_hom_id]

-- The interface asks for `Fintype Λ`, as its consumers have it. The proof needs only finiteness.
set_option linter.unusedFintypeInType false in
/-- The unitary of a child pair: it carries the old group copies with the vacancies inserted to the
prescribed combinations of pairs of child copies. `module: pair-unitary.exists` -/
theorem exists_pairUnitary {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {i : 𝟙_ C ⟶ Y} (hi : i ≫ i† = 𝟙 _) {t s d d' : ℕ}
    {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ'] [DecidableEq Λ]
    {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)} (hg : IsUnitCopies g)
    {g' : Fin d' × Λ' → (𝟙_ C ⟶ tensorPow Y s)} (hg' : IsUnitCopies g')
    (P : Fin d → Fin d' × Fin d' → ℂ)
    (hP : ∀ a a', ∑ x, starRingEnd ℂ (P a x) * P a' x = if a = a' then 1 else 0)
    (μ : Λ → Λ' × Λ' → ℂ)
    (hμ : ∀ r r', ∑ x, starRingEnd ℂ (μ r x) * μ r' x = if r = r' then 1 else 0)
    (u : List Bool) (hu : u.length = 2 * s) (ht : u.count true = t) :
    ∃ U : tensorPow Y (2 * s) ⟶ tensorPow Y (2 * s), U ≫ U† = 𝟙 _ ∧ U† ≫ U = 𝟙 _ ∧
      ∀ a r, g (a, r) ≫ detailInsertion Y i u hu ht ≫ U =
        ∑ x : Fin d' × Fin d', ∑ y : Λ' × Λ', (P a x * μ r y) •
          (unitWord g' 2 ![(x.1, y.1), (x.2, y.2)] ≫ (blockPowerIso Y s 2).hom) := by
  have hv := isUnitCopies_comp hg (detailInsertion_comp_dagger Y i hi u hu ht)
  have hreg : (blockPowerIso Y s 2).hom ≫ (blockPowerIso Y s 2).hom† = 𝟙 _ := by
    rw [(blockPowerIso_isUnitary Y s 2).dagger_hom, Iso.hom_inv_id]
  have hwords := isUnitCopies_comp (hg'.unitWord 2) hreg
  have he : IsUnitCopies fun k : (Fin d' × Fin d') × (Λ' × Λ') ↦
      unitWord g' 2 ![(k.1.1, k.2.1), (k.1.2, k.2.2)] ≫ (blockPowerIso Y s 2).hom := by
    refine ⟨fun k ↦ hwords.1 _, fun k l h ↦ hwords.2 _ _ fun hkl ↦ h ?_⟩
    have h₀ := congrFun hkl 0
    have h₁ := congrFun hkl 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq] at h₀ h₁
    exact Prod.ext (Prod.ext h₀.1 h₁.1) (Prod.ext h₀.2 h₁.2)
  obtain ⟨U, hU, hU', hUv⟩ := exists_unitary_comp hv (isUnitCopies_sum he hP hμ)
  refine ⟨U, hU, hU', fun a r ↦ ?_⟩
  rw [← Category.assoc, hUv (a, r), Fintype.sum_prod_type]

end CategoryTheory.Center
