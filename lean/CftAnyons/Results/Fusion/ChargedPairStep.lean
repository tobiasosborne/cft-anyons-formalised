/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.ChargedGroupCode
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.PunctureProjection
public import CftAnyons.Defs.WordSum
public import CftAnyons.Results.Carrier.OneMarkRotation
public import CftAnyons.Results.Fusion.ChargedGroupCode
public import CftAnyons.Results.Fusion.ChargedPairStep.Words
public import CftAnyons.Results.Fusion.GroupWords
public import CftAnyons.Results.Fusion.InsertionIsometry
public import CftAnyons.Results.Fusion.ObjectCopiesUnitary
public import CftAnyons.Results.Fusion.RingOfBlocks

/-!
# The pair step at every puncture

Module `charged-pair-step`. After the insertion of the vacancies, one unitary per parent acts on the
`2s` sites of its two children. The empty group goes to two empty groups, and the mark at a block of
a group goes to the normalised wave over the blocks of the two children that it covers. One unitary
serves all marks. The product of these unitaries carries the coherent wave of the parents to the
coherent wave of the children at every puncture, along the product of the parent isometries of a
refinement circuit.

## Main results

* `CategoryTheory.Center.exists_chargedPairLift`: the unitary natural families of the pairs.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open scoped InnerProductSpace DaggerCategory

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-! ### Orthonormal copies of objects -/

omit [Linear ℂ C] [IsUnitaryFusionCategory C] [MonoidalCategory C] in
/-- Composition with an isometry preserves orthonormal copies. -/
private theorem isObjectCopies_comp {X Z : C} {κ : Type*} {A : κ → C} {v : ∀ i, A i ⟶ X}
    (hv : IsObjectCopies v) {F : X ⟶ Z} (hF : F ≫ F† = 𝟙 _) : IsObjectCopies fun i ↦ v i ≫ F := by
  have key (j k : κ) : (v j ≫ F) ≫ (v k ≫ F)† = v j ≫ (v k)† := by
    rw [DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hF]
  exact ⟨fun j ↦ (key j j).trans (hv.1 j), fun j k h ↦ (key j k).trans (hv.2 j k h)⟩

/-- The product of two combinations of two families. -/
private theorem sum_comp_dagger_sum {A A' X : C} {J K : Type*} [Fintype J] [Fintype K]
    (p : J → (A ⟶ X)) (p' : K → (A' ⟶ X)) (α : J → ℂ) (β : K → ℂ) :
    (∑ j, α j • p j) ≫ (∑ k, β k • p' k)† =
      ∑ j, ∑ k, (α j * starRingEnd ℂ (β k)) • (p j ≫ (p' k)†) := by
  simp only [DaggerCategory.dagger_sum, Preadditive.sum_comp, Preadditive.comp_sum,
    DaggerLinear.dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]
  rfl

/-- The product of two combinations of families that are orthonormal to each other if `P` holds and
orthogonal otherwise. -/
private theorem sum_comp_dagger_sum_of {A X : C} {J : Type*} [Fintype J] [DecidableEq J]
    {p p' : J → (A ⟶ X)} {P : Prop} [Decidable P]
    (h : ∀ j k, p j ≫ (p' k)† = if j = k ∧ P then 𝟙 A else 0) (α β : J → ℂ) :
    (∑ j, α j • p j) ≫ (∑ k, β k • p' k)† =
      if P then (∑ j, α j * starRingEnd ℂ (β j)) • 𝟙 A else 0 := by
  rw [sum_comp_dagger_sum]
  by_cases hP : P
  · simp [h, hP, Finset.sum_smul]
  · simp [h, hP]

/-! ### The letters of a pair of children -/

section Pair

variable {ι : Type*} {b : ι → C} {B : C} {d d' R R' δ : ℕ}

/-- The word of a pair of children with the mark `r` in the child `z.1` at its block `z.2`. -/
private abbrev pairMark (v : Fin d' → (𝟙_ C ⟶ B)) (c : ∀ r, Fin d' → Fin R' → (b r ⟶ B)) (r : ι)
    (y : Fin 2 → Fin d') (z : Fin 2 × Fin R') : b r ⟶ tensorPow B 2 :=
  markWord (c r (y z.1) z.2) v 2 z.1 y

/-- The image of the spin letter `x` of a parent. -/
private def spinImage (v : Fin d' → (𝟙_ C ⟶ B)) (P : Fin d → (Fin 2 → Fin d') → ℂ) (x : Fin d) :
    𝟙_ C ⟶ tensorPow B 2 :=
  ∑ y, P x y • unitWord v 2 y

/-- The image of the spin letter `x` with the mark `r` at the block `i` of a parent: the wave `θ r`
over the blocks of the children that this block covers. -/
private def markImage (v : Fin d' → (𝟙_ C ⟶ B)) (c : ∀ r, Fin d' → Fin R' → (b r ⟶ B))
    (P : Fin d → (Fin 2 → Fin d') → ℂ) (θ : ι → Fin δ → ℂ) (σ : Fin R × Fin δ ≃ Fin 2 × Fin R')
    (r : ι) (x : Fin d) (i : Fin R) : b r ⟶ tensorPow B 2 :=
  ∑ j : (Fin 2 → Fin d') × Fin δ, (P x j.1 * θ r j.2) • pairMark v c r j.1 (σ (i, j.2))

/-- The images of the letters of a parent. -/
private def pairTarget (v : Fin d' → (𝟙_ C ⟶ B)) (c : ∀ r, Fin d' → Fin R' → (b r ⟶ B))
    (P : Fin d → (Fin 2 → Fin d') → ℂ) (θ : ι → Fin δ → ℂ) (σ : Fin R × Fin δ ≃ Fin 2 × Fin R') :
    ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow B 2
  | (x, none) => spinImage v P x
  | (x, some (r, i)) => markImage v c P θ σ r x i

variable {v : Fin d' → (𝟙_ C ⟶ B)} {c : ∀ r, Fin d' → Fin R' → (b r ⟶ B)}

private theorem pairMark_comp_dagger (hv : IsUnitCopies v) (hcv : ∀ r x i l, c r x i ≫ (v l)† = 0)
    (hvc : ∀ r x i l, v l ≫ (c r x i)† = 0) (r : ι)
    (hc : ∀ x i x' i', c r x i ≫ (c r x' i')† = if x = x' ∧ i = i' then 𝟙 (b r) else 0)
    (y y₁ : Fin 2 → Fin d') (z z₁ : Fin 2 × Fin R') :
    pairMark v c r y z ≫ (pairMark v c r y₁ z₁)† = if y = y₁ ∧ z = z₁ then 𝟙 (b r) else 0 := by
  rw [markWord_comp_dagger _ _ hv (hcv _ _ _) (hvc _ _ _), hc, ← ite_and]
  refine if_congr ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ ↦ ⟨funext fun l ↦ ?_, Prod.ext h₁ h₄⟩, ?_⟩ rfl rfl
  · by_cases hl : l = z.1
    · rw [hl, h₃, h₁]
    · exact h₂ l hl
  · rintro ⟨rfl, rfl⟩
    simp

private theorem spinImage_comp_dagger (hv : IsUnitCopies v) {P : Fin d → (Fin 2 → Fin d') → ℂ}
    (hP : ∀ x x', ∑ y, P x y * starRingEnd ℂ (P x' y) = if x = x' then 1 else 0) (x x' : Fin d) :
    spinImage v P x ≫ (spinImage v P x')† = if x = x' then 𝟙 (𝟙_ C) else 0 := by
  refine (sum_comp_dagger_sum_of (P := True) (fun y y' ↦ ?_) _ _).trans ?_
  · simpa using unitWord_comp_unitWord_dagger hv 2 y y'
  · rw [ite_eq_left trivial, hP]
    split_ifs <;> simp

private theorem markImage_comp_dagger (hv : IsUnitCopies v)
    (hcv : ∀ r x i l, c r x i ≫ (v l)† = 0) (hvc : ∀ r x i l, v l ≫ (c r x i)† = 0) (r : ι)
    (hc : ∀ x i x' i', c r x i ≫ (c r x' i')† = if x = x' ∧ i = i' then 𝟙 (b r) else 0)
    {P : Fin d → (Fin 2 → Fin d') → ℂ}
    (hP : ∀ x x', ∑ y, P x y * starRingEnd ℂ (P x' y) = if x = x' then 1 else 0)
    {θ : ι → Fin δ → ℂ} (hθ : ∑ w, θ r w * starRingEnd ℂ (θ r w) = 1)
    (σ : Fin R × Fin δ ≃ Fin 2 × Fin R') (x x' : Fin d) (i i' : Fin R) :
    markImage v c P θ σ r x i ≫ (markImage v c P θ σ r x' i')† =
      if x = x' ∧ i = i' then 𝟙 (b r) else 0 := by
  refine (sum_comp_dagger_sum_of (P := i = i') (fun j j' ↦ ?_) _ _).trans ?_
  · refine (pairMark_comp_dagger hv hcv hvc r hc _ _ _ _).trans (if_congr ?_ rfl rfl)
    rw [σ.apply_eq_iff_eq, Prod.ext_iff, Prod.ext_iff]
    tauto
  · have hs : ∑ j : (Fin 2 → Fin d') × Fin δ, P x j.1 * θ r j.2 *
        starRingEnd ℂ (P x' j.1 * θ r j.2) = if x = x' then 1 else 0 := by
      refine Eq.trans ?_ ((congrArg₂ (· * ·) (hP x x') hθ).trans (mul_one _))
      rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_mul]; ring
    rw [hs]
    by_cases hx : x = x' <;> by_cases hi : i = i' <;> simp [hx, hi]

private theorem markImage_comp_dagger_spinImage (hcv : ∀ r x i l, c r x i ≫ (v l)† = 0) (r : ι)
    (P : Fin d → (Fin 2 → Fin d') → ℂ) (θ : ι → Fin δ → ℂ) (σ : Fin R × Fin δ ≃ Fin 2 × Fin R')
    (x x' : Fin d) (i : Fin R) : markImage v c P θ σ r x i ≫ (spinImage v P x')† = 0 := by
  refine (sum_comp_dagger_sum _ _ _ _).trans
    (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_)
  rw [markWord_comp_dagger_unitWord (hcv _ _ _), smul_zero]

private theorem markImage_comp_dagger_of_ne (hv : IsUnitCopies v)
    (hcv : ∀ r x i l, c r x i ≫ (v l)† = 0) (hvc : ∀ r x i l, v l ≫ (c r x i)† = 0) {r r' : ι}
    (hc : ∀ x i x' i', c r x i ≫ (c r' x' i')† = 0)
    (P : Fin d → (Fin 2 → Fin d') → ℂ) (θ : ι → Fin δ → ℂ) (σ : Fin R × Fin δ ≃ Fin 2 × Fin R')
    (x x' : Fin d) (i i' : Fin R) :
    markImage v c P θ σ r x i ≫ (markImage v c P θ σ r' x' i')† = 0 := by
  refine (sum_comp_dagger_sum _ _ _ _).trans
    (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_)
  rw [markWord_comp_dagger _ _ hv (hcv _ _ _) (hvc _ _ _), hc, ite_self, smul_zero]

private theorem isObjectCopies_pairTarget
    {g' : ∀ x : Fin d' × Option (ι × Fin R'), markObj b (x.2.map _root_.Prod.fst) ⟶ B}
    (hg' : IsObjectCopies g') {P : Fin d → (Fin 2 → Fin d') → ℂ}
    (hP : ∀ x x', ∑ y, P x y * starRingEnd ℂ (P x' y) = if x = x' then 1 else 0)
    {θ : ι → Fin δ → ℂ} (hθ : ∀ r, ∑ w, θ r w * starRingEnd ℂ (θ r w) = 1)
    (σ : Fin R × Fin δ ≃ Fin 2 × Fin R') : IsObjectCopies
      (pairTarget (fun x ↦ g' (x, none)) (fun r x i ↦ g' (x, some (r, i))) P θ σ) := by
  have hv : IsUnitCopies (fun x ↦ g' (x, none) : Fin d' → (𝟙_ C ⟶ B)) :=
    ⟨fun x ↦ hg'.1 (x, none), fun x y h ↦ hg'.2 (x, none) (y, none) (by simpa using h)⟩
  have hcv (r : ι) (x : Fin d') (i : Fin R') (l : Fin d') :
      (g' (x, some (r, i)) : b r ⟶ B) ≫ (g' (l, none) : 𝟙_ C ⟶ B)† = 0 :=
    hg'.2 (x, some (r, i)) (l, none) (by simp)
  have hvc (r : ι) (x : Fin d') (i : Fin R') (l : Fin d') :
      (g' (l, none) : 𝟙_ C ⟶ B) ≫ (g' (x, some (r, i)) : b r ⟶ B)† = 0 :=
    hg'.2 (l, none) (x, some (r, i)) (by simp)
  have hc (r : ι) (x : Fin d') (i : Fin R') (x' : Fin d') (i' : Fin R') :
      (g' (x, some (r, i)) : b r ⟶ B) ≫ (g' (x', some (r, i')) : b r ⟶ B)† =
        if x = x' ∧ i = i' then 𝟙 (b r) else 0 := by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact hg'.1 (x, some (r, i))
    · exact hg'.2 (x, some (r, i)) (x', some (r, i')) (by simpa using h)
  refine ⟨?_, ?_⟩
  · rintro ⟨x, _ | ⟨r, i⟩⟩
    · exact (spinImage_comp_dagger hv hP x x).trans (ite_eq_left rfl)
    · exact (markImage_comp_dagger hv hcv hvc r (hc r) hP (hθ r) σ x x i i).trans
        (ite_eq_left ⟨rfl, rfl⟩)
  · rintro ⟨x, _ | ⟨r, i⟩⟩ ⟨x', _ | ⟨r', i'⟩⟩ h
    · exact (spinImage_comp_dagger hv hP x x').trans (ite_eq_right fun e ↦ h (by rw [e]))
    · have := congrArg DaggerCategory.dagger
        (markImage_comp_dagger_spinImage hcv r' P θ σ x' x i')
      exact (by simpa using this : spinImage _ P x ≫ (markImage _ _ P θ σ r' x' i')† = 0)
    · exact markImage_comp_dagger_spinImage hcv r P θ σ x x' i
    · by_cases hr : r = r'
      · subst hr
        exact (markImage_comp_dagger hv hcv hvc r (hc r) hP (hθ r) σ x x' i i').trans
          (ite_eq_right fun e ↦ h (by rw [e.1, e.2]))
      · exact markImage_comp_dagger_of_ne hv hcv hvc
          (fun x i x' i' ↦ hg'.2 (x, some (r, i)) (x', some (r', i')) (by simp [hr])) P θ σ x x' i i'

end Pair

/-- The unitary of a pair of children: one unitary for all letters of the parent, with and without a
mark. -/
private theorem exists_pairIso {ι : Type*} [Finite ι] {b : ι → C} {Y : C} {i : 𝟙_ C ⟶ Y}
    (hi : i ≫ i† = 𝟙 _) {t s d d' R R' δ : ℕ}
    {g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y t}
    (hg : IsObjectCopies g)
    {g' : ∀ x : Fin d' × Option (ι × Fin R'), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y s}
    (hg' : IsObjectCopies g') {P : Fin d → (Fin 2 → Fin d') → ℂ}
    (hP : ∀ x x', ∑ y, P x y * starRingEnd ℂ (P x' y) = if x = x' then 1 else 0)
    {θ : ι → Fin δ → ℂ} (hθ : ∀ r, ∑ v, θ r v * starRingEnd ℂ (θ r v) = 1)
    (σ : Fin R × Fin δ ≃ Fin 2 × Fin R') (u : List Bool) (hu : u.length = 2 * s)
    (ht : u.count true = t) :
    ∃ U : tensorPow Y (2 * s) ⟶ tensorPow Y (2 * s), U ≫ U† = 𝟙 _ ∧ U† ≫ U = 𝟙 _ ∧
      ∀ x, (g x ≫ detailInsertion Y i u hu ht) ≫ U =
        pairTarget (fun x ↦ g' (x, none)) (fun r x i ↦ g' (x, some (r, i))) P θ σ x ≫
          (blockPowerIso Y s 2).hom := by
  have hF : (blockPowerIso Y s 2).hom ≫ (blockPowerIso Y s 2).hom† = 𝟙 _ := by
    rw [(blockPowerIso_isUnitary Y s 2).dagger_hom, Iso.hom_inv_id]
  obtain ⟨U, hU, h⟩ := IsObjectCopies.exists_isUnitary _ _
    (isObjectCopies_comp hg (detailInsertion_comp_dagger Y i hi u hu ht))
    (isObjectCopies_comp (isObjectCopies_pairTarget hg' hP hθ σ) hF)
  exact ⟨U.hom, by rw [hU.dagger_hom, U.hom_inv_id], by rw [hU.dagger_hom, U.inv_hom_id], h⟩

end CategoryTheory.Center
