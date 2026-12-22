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
public import CftAnyons.ForMathlib.FinRotatePow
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
          (fun x i x' i' ↦ hg'.2 (x, some (r, i)) (x', some (r', i')) (by simp [hr]))
          P θ σ x x' i i'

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

/-! ### Regrouped words with a mark on the ring -/

section Ring

variable {A b Y : C} {N c M : ℕ}

/-- The map `f` followed by the word of `N` cells of `c` sites with the letter `k` in the cell `a`,
regrouped to `M = N * c` sites. -/
private def ringMark (e : N * c = M) (f : A ⟶ b) (k : b ⟶ tensorPow Y c) (a : Fin N)
    (h : Fin N → (𝟙_ C ⟶ tensorPow Y c)) : A ⟶ tensorPow Y M :=
  (f ≫ markWord k id N a h ≫ (blockPowerIso Y c N).hom) ≫ eqToHom (by rw [e])

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem ringMark_rfl (f : A ⟶ b) (k : b ⟶ tensorPow Y c) (a : Fin N)
    (h : Fin N → (𝟙_ C ⟶ tensorPow Y c)) :
    ringMark rfl f k a h = f ≫ markWord k id N a h ≫ (blockPowerIso Y c N).hom :=
  Category.comp_id _

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem ringMark_insertion (i : 𝟙_ C ⟶ Y) {t : ℕ} (u : List Bool) (hu : u.length = c)
    (ht : u.count true = t) (hM : (List.replicate N u).flatten.length = M)
    (hN : (List.replicate N u).flatten.count true = N * t) (e : N * c = M) (f : A ⟶ b)
    (k : b ⟶ tensorPow Y t) (a : Fin N) (h : Fin N → (𝟙_ C ⟶ tensorPow Y t)) :
    ringMark rfl f k a h ≫ detailInsertion Y i (List.replicate N u).flatten hM hN =
      ringMark e f (k ≫ detailInsertion Y i u hu ht) a
        fun p ↦ h p ≫ detailInsertion Y i u hu ht := by
  subst e
  rw [ringMark_rfl, ringMark_rfl, Category.assoc,
    markWord_blockPowerIso_detailInsertion i u hu ht k N hM hN a h]

/-- The expansion of the word of the images of the letters of the parents in the words of the
children. -/
private theorem ringMark_images {ι : Type*} {b : ι → C} {n s d d' R R' δ : ℕ}
    (e : n * (2 * s) = n * 2 * s) (v : Fin d' → (𝟙_ C ⟶ tensorPow Y s))
    (c : ∀ r, Fin d' → Fin R' → (b r ⟶ tensorPow Y s)) (P : Fin n → Fin d → (Fin 2 → Fin d') → ℂ)
    (θ : ι → Fin δ → ℂ) (σ : Fin R × Fin δ ≃ Fin 2 × Fin R') (r : ι) (f : A ⟶ b r)
    (x : Fin n → Fin d) (a : Fin n) (i : Fin R) :
    ringMark e f (markImage v c (P a) θ σ r (x a) i ≫ (blockPowerIso Y s 2).hom) a
        (fun p ↦ spinImage v (P p) (x p) ≫ (blockPowerIso Y s 2).hom) =
      ∑ z : Fin n → Fin 2 → Fin d', (∏ p, P p (x p) (z p)) • ∑ w, θ r w •
        ringMark rfl f (c r (z a (σ (i, w)).1) (σ (i, w)).2) (finProdFinEquiv (a, (σ (i, w)).1))
          fun j ↦ v (z j.divNat j.modNat) := by
  have hm : markImage v c (P a) θ σ r (x a) i ≫ (blockPowerIso Y s 2).hom =
      ∑ y, P a (x a) y • ((∑ w, θ r w • pairMark v c r y (σ (i, w))) ≫
        (blockPowerIso Y s 2).hom) := by
    simp only [markImage, Fintype.sum_prod_type, Preadditive.sum_comp, Linear.smul_comp,
      Finset.smul_sum, smul_smul]
  have hs (p : Fin n) : spinImage v (P p) (x p) ≫ (blockPowerIso Y s 2).hom =
      ∑ y, P p (x p) y • (unitWord v 2 y ≫ (blockPowerIso Y s 2).hom) := by
    simp only [spinImage, Preadditive.sum_comp, Linear.smul_comp]
  have hz (z : Fin n → Fin 2 → Fin d') (w : Fin δ) :
      ringMark e f (pairMark v c r (z a) (σ (i, w)) ≫ (blockPowerIso Y s 2).hom) a
          (fun p ↦ unitWord v 2 (z p) ≫ (blockPowerIso Y s 2).hom) =
        ringMark rfl f (c r (z a (σ (i, w)).1) (σ (i, w)).2) (finProdFinEquiv (a, (σ (i, w)).1))
          fun j ↦ v (z j.divNat j.modNat) := by
    have h := markWord_unitWord_blockPowerIso s 2 (c r (z a (σ (i, w)).1) (σ (i, w)).2) (σ (i, w)).1
      n a (finProdFinEquiv (a, (σ (i, w)).1)) (by simp; ring) fun p ε ↦ v (z p ε)
    simp only [unitWord_id_comp, markWord_id_comp] at h
    rw [ringMark, h, ringMark_rfl]
    simp [markWord_id_comp]
  simp only [hm, hs]
  rw [ringMark, markWord_sum (fun y ↦ (∑ w, θ r w • pairMark v c r y (σ (i, w))) ≫
    (blockPowerIso Y s 2).hom) (fun y ↦ unitWord v 2 y ≫ (blockPowerIso Y s 2).hom) n a
      fun p y ↦ P p (x p) y]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (_ • ·) ?_
  simp only [Preadditive.sum_comp, Linear.smul_comp, markWord_sum_smul, Preadditive.comp_sum,
    Linear.comp_smul]
  exact Finset.sum_congr rfl fun w _ ↦ congrArg (_ • ·) (hz z w)

/-- One gate per cell: unitary families in the arc subalgebras of the cells that change the letters
of the words at every puncture. -/
private theorem exists_cellGates (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n c l M : ℕ}
    [NeZero n] [NeZero M] (e : n * c = M) (hl : c + l = M)
    (U : Fin n → (tensorPow Y c ⟶ tensorPow Y c))
    (hU : ∀ p, U p ≫ (U p)† = 𝟙 _) (hU' : ∀ p, (U p)† ≫ U p = 𝟙 _) :
    ∃ W : Fin n → naturalFamilyAlgebra C Y M,
      (∀ p, W p ∈ unitary (naturalFamilyAlgebra C Y M) ∧
        W p ∈ arcSubalgebra Y Y' hl ((c * p.val : ℕ) : ZMod M)) ∧
      ∀ (q : Puncture C) {b : C} (f : q.obj.obj.1 ⟶ b) (k : b ⟶ tensorPow Y c) (a : Fin n)
        (h : Fin n → (𝟙_ C ⟶ tensorPow Y c)),
        punctureProjection q Y M ((List.finRange n).map W).prod (ringMark e f k a h) =
          (ringMark e f (k ≫ U a) a fun p ↦ h p ≫ U p : q.obj.obj.1 ⟶ tensorPow Y M) := by
  classical
  let := tensorPowExactPairing Y Y' c
  have hn : 1 + (n - 1) = n := by have := NeZero.pos n; omega
  choose W hWa hWu hW using fun p ↦ exists_unitary_cellArc Y Y' e hl hn (U p) p
  refine ⟨W, fun p ↦ ⟨hWu p (hU p) (hU' p), by rw [mul_comm]; exact hWa p⟩, fun q b f k a h ↦ ?_⟩
  have one (p : Fin n) (k : b ⟶ tensorPow Y c) (h : Fin n → (𝟙_ C ⟶ tensorPow Y c)) :
      punctureProjection q Y M (W p) (ringMark e f k a h) =
        (ringMark e f (if p = a then k ≫ U p else k) a (Function.update h p (h p ≫ U p)) :
          q.obj.obj.1 ⟶ tensorPow Y M) := by
    have hr (k : b ⟶ tensorPow Y c) (h : Fin n → (𝟙_ C ⟶ tensorPow Y c)) : ringMark e f k a h =
        ((f ≫ markWord k id n a h) ≫ (blockPowerIso Y c n).hom) ≫ eqToHom (by rw [e]) := by
      simp only [ringMark, Category.assoc]
    refine (congrArg _ (hr k h)).trans ((hW p q _).trans ?_)
    refine Eq.trans ?_ (hr _ _).symm
    exact congrArg (fun g : q.obj.obj.1 ⟶ tensorPow (tensorPow Y c) n ↦
      (g ≫ (blockPowerIso Y c n).hom) ≫ eqToHom (by rw [e]))
        (arcOp_cell_comp_markWord q.obj.obj (tensorPow Y c) (dualPow Y' c) hn (U p) p a f k h)
  have all (l : List (Fin n)) (hl : l.Nodup) :
      punctureProjection q Y M (l.map W).prod (ringMark e f k a h) =
        (ringMark e f (if a ∈ l then k ≫ U a else k) a
          (fun p ↦ if p ∈ l then h p ≫ U p else h p) : q.obj.obj.1 ⟶ tensorPow Y M) := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, map_one, List.not_mem_nil, ite_false]
      rfl
    | cons p l ih =>
      obtain ⟨hp, hl⟩ := List.nodup_cons.1 hl
      rw [List.map_cons, List.prod_cons, map_mul]
      refine (congrArg (punctureProjection q Y M (W p)) (ih hl)).trans ((one p _ _).trans ?_)
      congr 1
      · by_cases ha : p = a
        · subst ha; simp [hp]
        · simp [ha, Ne.symm ha]
      · funext p'
        by_cases hp' : p' = p
        · subst hp'; simp [hp]
        · simp [hp']
  have := all (List.finRange n) (List.nodup_finRange n)
  simp only [List.mem_finRange, ite_true] at this
  exact this

end Ring

/-! ### The wave -/

/-- The blocks of a group and the positions that each covers are the blocks of the two children. -/
private def splitEquiv {R R' δ : ℕ} (h : R * δ = 2 * R') : Fin R × Fin δ ≃ Fin 2 × Fin R' :=
  (finProdFinEquiv.trans (finCongr h)).trans finProdFinEquiv.symm

private theorem splitEquiv_val {R R' δ : ℕ} (h : R * δ = 2 * R') (i : Fin R) (w : Fin δ) :
    (splitEquiv h (i, w)).1.val * R' + (splitEquiv h (i, w)).2.val = δ * i.val + w.val := by
  have key : finProdFinEquiv (splitEquiv h (i, w)) = finCongr h (finProdFinEquiv (i, w)) :=
    Equiv.apply_symm_apply _ _
  have := congrArg Fin.val key
  simp only [finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast] at this
  rw [mul_comm, add_comm, this, add_comm]

/-- The old wave spread over the positions that each block covers is the new wave. -/
private theorem sum_wave {V : Type*} [AddCommGroup V] [Module ℂ V] {n R R' δ : ℕ}
    (h : R * δ = 2 * R') (q : ℂ) (T : Fin (n * 2) → Fin R' → V) :
    (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) • ∑ a : Fin n, ∑ i : Fin R,
        (q ^ δ) ^ (a.val * R + i.val) • ∑ w : Fin δ, (((Real.sqrt δ)⁻¹ : ℝ) * q ^ w.val : ℂ) •
          T (finProdFinEquiv (a, (splitEquiv h (i, w)).1)) (splitEquiv h (i, w)).2 =
      (((Real.sqrt (n * 2 * R' : ℕ))⁻¹ : ℝ) : ℂ) • ∑ μ : Fin (n * 2), ∑ i' : Fin R',
        q ^ (μ.val * R' + i'.val) • T μ i' := by
  have hc : (((Real.sqrt (n * 2 * R' : ℕ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt δ)⁻¹ : ℝ) : ℂ) := by
    rw [mul_assoc, ← h, ← mul_assoc, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv,
      Complex.ofReal_mul]
  rw [hc, mul_smul]
  congr 1
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Fintype.sum_prod_type' (f := fun (ε : Fin 2) (i' : Fin R') ↦
    q ^ ((finProdFinEquiv (a, ε)).val * R' + i'.val) • T (finProdFinEquiv (a, ε)) i'),
    ← (splitEquiv h).sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  have hp : (finProdFinEquiv (a, (splitEquiv h (i, w)).1)).val * R' + (splitEquiv h (i, w)).2.val =
      δ * (a.val * R + i.val) + w.val := by
    have h₁ := splitEquiv_val h i w
    rw [finProdFinEquiv_apply_val]
    calc _ = a.val * (2 * R') + ((splitEquiv h (i, w)).1.val * R' +
            (splitEquiv h (i, w)).2.val) := by ring
      _ = _ := by rw [h₁, ← h]; ring
  rw [hp, pow_add, pow_mul]
  ring

private theorem smul_sum_comm {V : Type*} [AddCommGroup V] [Module ℂ V] {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (k : ℂ) (φ : α → β → ℂ) (K : γ → ℂ) (T : γ → α → β → V) :
    k • ∑ a, ∑ i, φ a i • ∑ z, K z • T z a i = ∑ z, K z • (k • ∑ a, ∑ i, φ a i • T z a i) := by
  simp only [Finset.smul_sum]
  refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm (φ a i) (K z), smul_comm k (K z)]

/-! ### The code in regrouped words -/

/-- The charged group code on the basis, in regrouped words. -/
private theorem chargedCode_ringMark {ι : Type*} {b : ι → C} {Y : C} {t n d R : ℕ} [NeZero n]
    (z : Center C) (a' : C) [ExactPairing z.1 a']
    (g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y t)
    (r : ι) (f : z.1 ⟶ b r) (q : ℂ) (x : ZMod n → Fin d) :
    chargedCode z a' g r f q (spinWordBasis n d x) =
      ((((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) • ∑ a : Fin n, ∑ i : Fin R, q ^ (a.val * R + i.val) •
        ringMark rfl f (g (x (ZMod.finEquiv n a), some (r, i))) a
          (fun p ↦ g (x (ZMod.finEquiv n p), none)) : z.1 ⟶ tensorPow Y (n * t)) := by
  refine (chargedCode_apply z a' g r f q x).trans (congrArg (_ • ·)
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ congrArg (_ • ·) ?_))
  exact (congrArg (fun k ↦ f ≫ k ≫ (blockPowerIso Y t n).hom)
    (markWord_id_comp (g (x (ZMod.finEquiv n a), some (r, i))) (fun x ↦ g (x, none)) a
      fun p ↦ x (ZMod.finEquiv n p)).symm).trans (ringMark_rfl _ _ _ _).symm

/-- A word on the children is a word of pairs on the parents. -/
private def childEquiv (n : ℕ) [NeZero (n * 2)] (β : Type*) :
    (ZMod (n * 2) → β) ≃ (Fin n → Fin 2 → β) :=
  ((finProdFinEquiv.trans (ZMod.finEquiv (n * 2)).toEquiv).symm.arrowCongr (Equiv.refl β)).trans
    (Equiv.curry _ _ _)

private theorem childEquiv_apply {n : ℕ} [NeZero (n * 2)] {β : Type*} (y : ZMod (n * 2) → β)
    (a : Fin n) (ε : Fin 2) :
    childEquiv n β y a ε = y (ZMod.finEquiv (n * 2) (finProdFinEquiv (a, ε))) := rfl

private theorem childEquiv_divNat {n : ℕ} [NeZero (n * 2)] {β : Type*} (y : ZMod (n * 2) → β)
    (j : Fin (n * 2)) : childEquiv n β y j.divNat j.modNat = y (ZMod.finEquiv (n * 2) j) :=
  congrArg (fun j ↦ y (ZMod.finEquiv (n * 2) j)) (finProdFinEquiv.apply_symm_apply j)

/-- The product of the parent isometries on the basis, over the words of pairs. -/
private theorem inner_pairOp_childEquiv {n d d' depth width : ℕ} [NeZero n] [NeZero (n * 2)]
    {hm : n * 2 = 2 * n}
    (L : BinCircuit n (n * 2) hm (spinWordBasis n d) (spinWordBasis (n * 2) d') depth width)
    (x : ZMod n → Fin d) (y : ZMod (n * 2) → Fin d') :
    ⟪spinWordBasis (n * 2) d' y, L.pairOp (spinWordBasis n d x)⟫_ℂ =
      ∏ p : Fin n, L.pair (ZMod.finEquiv n p) (x (ZMod.finEquiv n p))
        (childEquiv n _ y p 0, childEquiv n _ y p 1) := by
  have h (p : Fin n) (ε : Fin 2) : 2 * ((ZMod.finEquiv n p).val : ZMod (n * 2)) + (ε.val : ZMod _) =
      ZMod.finEquiv (n * 2) (finProdFinEquiv (p, ε)) := by
    rw [finEquiv_eq_natCast, finEquiv_eq_natCast, ZMod.val_natCast_of_lt p.isLt,
      finProdFinEquiv_apply_val]
    push_cast
    ring
  rw [L.inner_pairOp, ← (ZMod.finEquiv n).toEquiv.prod_comp]
  refine Finset.prod_congr rfl fun p _ ↦ congrArg _ (Prod.ext (congrArg y ?_) (congrArg y ?_))
  · simpa using h p 0
  · simpa using h p 1

/-- The pair families of all parents, at every puncture and for every mark.
`module: charged-pair-step.exists` -/
theorem exists_chargedPairLift {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {i : 𝟙_ C ⟶ Y}
    (hi : i ≫ i† = 𝟙 _) {ι : Type*} [Finite ι] {b : ι → C}
    {n m t s d d' R R' depth width : ℕ} [NeZero n] [NeZero m] [NeZero (m * s)]
    (hm : m = 2 * n) (hts : t ≤ 2 * s) (hR : 0 < R) (hR' : 0 < R') (hRR : R ∣ 2 * R')
    {g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y t}
    (hg : IsObjectCopies g)
    {g' : ∀ x : Fin d' × Option (ι × Fin R'), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y s}
    (hg' : IsObjectCopies g')
    (L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m d') depth width)
    {q : ι → ℂ} (hq : ∀ c, ‖q c‖ = 1) (w : List Bool)
    (hw : w =
      (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten)
    (hM : w.length = m * s) (hN : w.count true = n * t) :
    ∃ (hpairs : 2 * s + (m * s - 2 * s) = m * s)
      (pairs : List (ℕ × naturalFamilyAlgebra C Y (m * s))),
      (∀ x ∈ pairs, x.2 ∈ unitary (naturalFamilyAlgebra C Y (m * s)) ∧
        x.2 ∈ arcSubalgebra Y Y' hpairs ((2 * s * x.1 : ℕ) : ZMod (m * s))) ∧
      ∀ (p : Puncture C) (c : ι) (f : p.obj.obj.1 ⟶ b c),
        punctureProjection p Y (m * s) (pairs.map (fun x ↦ x.2)).prod ∘L
            ringPostcomp p.obj.obj p.dual (detailInsertion Y i w hM hN) ∘L
              chargedCode p.obj.obj p.dual g c f (q c ^ (2 * R' / R)) =
          chargedCode p.obj.obj p.dual g' c f (q c) ∘L L.pairOp := by
  classical
  obtain rfl : n * 2 = m := by omega
  obtain ⟨δ, hδ⟩ := hRR
  have hδ₀ : 0 < δ := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have e : n * (2 * s) = n * 2 * s := (Nat.mul_assoc _ _ _).symm
  have hpairs : 2 * s + (n * 2 * s - 2 * s) = n * 2 * s := Nat.add_sub_cancel'
    (Nat.mul_le_mul_right s (by have := NeZero.pos n; omega))
  subst hw
  have hu : (List.replicate t true ++ List.replicate (2 * s - t) false).length = 2 * s := by
    simp [hts]
  have ht : (List.replicate t true ++ List.replicate (2 * s - t) false).count true = t := by
    simp [List.count_replicate]
  let P (p : Fin n) (x : Fin d) (y : Fin 2 → Fin d') : ℂ :=
    L.pair (ZMod.finEquiv n p) x (y 0, y 1)
  have hP (p : Fin n) (x x' : Fin d) :
      ∑ y, P p x y * starRingEnd ℂ (P p x' y) = if x = x' then 1 else 0 := by
    refine Eq.trans ?_ (((hasSum_fintype _).unique
      (L.hasSum_pair (ZMod.finEquiv n p) x' x)).trans (by split_ifs <;> simp_all))
    rw [← (finTwoArrowEquiv (Fin d')).sum_comp]
    exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  let θ (c : ι) (w : Fin δ) : ℂ := ((Real.sqrt δ)⁻¹ : ℝ) * q c ^ w.val
  have hθ (c : ι) : ∑ w, θ c w * starRingEnd ℂ (θ c w) = 1 := by
    have h (w : Fin δ) : θ c w * starRingEnd ℂ (θ c w) = ((δ : ℝ)⁻¹ : ℝ) := by
      rw [Complex.mul_conj', norm_mul, norm_pow, hq, one_pow, mul_one, Complex.norm_real,
        Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg δ)]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ₀.ne'
    push_cast
    exact mul_inv_cancel₀ this
  choose U hU hU' hUg using fun p : Fin n ↦
    exists_pairIso hi hg hg' (hP p) hθ (splitEquiv hδ.symm) _ hu ht
  obtain ⟨W, hW, hG⟩ := exists_cellGates Y Y' e hpairs U hU hU'
  refine ⟨hpairs, (List.finRange n).map fun p ↦ (p.val, W p), ?_, fun p c f ↦ ?_⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact hW a
  rw [List.map_map, Nat.div_eq_of_eq_mul_right hR hδ]
  refine wordBasis_ext (b := spinWordBasis n d) fun x ↦ ?_
  let Φ : (p.obj.obj.1 ⟶ tensorPow Y (n * t)) →ₗ[ℂ] (p.obj.obj.1 ⟶ tensorPow Y (n * 2 * s)) :=
    (punctureProjection p Y (n * 2 * s) ((List.finRange n).map W).prod ∘L
      ringPostcomp p.obj.obj p.dual (detailInsertion Y i _ hM hN)).toLinearMap
  let T (z : Fin n → Fin 2 → Fin d') (μ : Fin (n * 2)) (i' : Fin R') :
      p.obj.obj.1 ⟶ tensorPow Y (n * 2 * s) :=
    ringMark rfl f (g' (z μ.divNat μ.modNat, some (c, i'))) μ
      fun j ↦ g' (z j.divNat j.modNat, none)
  have key (a : Fin n) (j : Fin R) : Φ (ringMark rfl f (g (x (ZMod.finEquiv n a), some (c, j))) a
      fun p ↦ g (x (ZMod.finEquiv n p), none)) =
        ∑ z, (∏ p, P p (x (ZMod.finEquiv n p)) (z p)) • ∑ w, θ c w •
          T z (finProdFinEquiv (a, (splitEquiv hδ.symm (j, w)).1))
            (splitEquiv hδ.symm (j, w)).2 := by
    refine (congrArg (punctureProjection p Y (n * 2 * s) ((List.finRange n).map W).prod)
      (ringMark_insertion i _ hu ht hM hN e f _ a _)).trans ((hG p f _ a _).trans ?_)
    refine Eq.trans ?_ ((ringMark_images e (fun x ↦ g' (x, none)) (fun r x i ↦ g' (x, some (r, i)))
      P θ (splitEquiv hδ.symm) c f (fun p ↦ x (ZMod.finEquiv n p)) a j).trans ?_)
    · exact congrArg₂ (fun k h ↦ ringMark e f k a h) (hUg a (_, some (c, j)))
        (funext fun p ↦ hUg p (_, none))
    · refine Finset.sum_congr rfl fun z _ ↦ congrArg (_ • ·) (Finset.sum_congr rfl fun w _ ↦
        congrArg (_ • ·) ?_)
      have h₀ := finProdFinEquiv.symm_apply_apply (a, (splitEquiv hδ.symm (j, w)).1)
      exact congrArg (fun l : Fin n × Fin 2 ↦ ringMark rfl f
        (g' (z l.1 l.2, some (c, (splitEquiv hδ.symm (j, w)).2)))
        (finProdFinEquiv (a, (splitEquiv hδ.symm (j, w)).1)) fun j ↦
          g' (z j.divNat j.modNat, none)) h₀.symm
  have lhs := congrArg Φ (chargedCode_ringMark p.obj.obj p.dual g c f (q c ^ δ) x)
  simp only [map_smul, map_sum, key] at lhs
  rw [smul_sum_comm] at lhs
  have wave (z : Fin n → Fin 2 → Fin d') := sum_wave (n := n) hδ.symm (q c) (T z)
  simp only [θ, wave] at lhs
  refine lhs.trans ?_
  have hx : L.pairOp (spinWordBasis n d x) = ∑ y, ⟪spinWordBasis (n * 2) d' y,
      L.pairOp (spinWordBasis n d x)⟫_ℂ • spinWordBasis (n * 2) d' y := by
    simpa only [HilbertBasis.repr_apply_apply] using
      ((spinWordBasis (n * 2) d').hasSum_repr _).unique (hasSum_fintype _)
  change _ = chargedCode p.obj.obj p.dual g' c f (q c) (L.pairOp _)
  rw [hx, map_sum, ← (childEquiv n (Fin d')).sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, inner_pairOp_childEquiv]
  refine congrArg (_ • ·)
    (Eq.trans ?_ (chargedCode_ringMark p.obj.obj p.dual g' c f (q c) y).symm)
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun i' _ ↦
    congrArg (_ • ·) ?_)
  let v (l : Fin d') : 𝟙_ C ⟶ tensorPow Y s := g' (l, none)
  let k (l : Fin d') : b c ⟶ tensorPow Y s := g' (l, some (c, i'))
  exact congrArg₂ (fun k h ↦ ringMark rfl f k μ h)
    (congrArg k (childEquiv_divNat y μ)) (funext fun j ↦ congrArg v (childEquiv_divNat y j))

end CategoryTheory.Center
