/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PairWord
public import CftAnyons.Results.Carrier.OneMarkRotation
public import CftAnyons.Results.Fusion.BendUnitary
public import CftAnyons.Results.Fusion.RingLocality

/-!
# A pair of charged letters on the ring, and its emission across the seam

Module `probe-seam`. A ring state with a mark letter in the cell `0` and a moving letter in a later
cell, and the action of operators on two neighbouring cells. An operator that emits the moving
letter to the left of the mark acts across the seam. There the bend map of the puncture carries the
moving letter from the front of the word to its end, and no other factor appears.

## Main results

* `CategoryTheory.pairWord_comp_dagger`: the words are orthogonal.
* `CategoryTheory.Center.arcOp_zero_comp_markWord_of_emit`: emission to the right of the mark.
* `CategoryTheory.Center.arcOp_comp_pairWord_castSucc`: one step of the moving letter.
* `CategoryTheory.Center.arcOp_last_comp_markWord`: emission across the seam.
* `CategoryTheory.Center.arcOp_last_comp_pairWord`: an operator on the pair across the seam.
* `CategoryTheory.Center.arcOp_last_comp_pairWord_of_absorb`: absorption across the seam.
* `CategoryTheory.Center.traceForm_comp_isometry_and_bend`: both emissions preserve the trace form.
-/

@[expose] public section

universe v u

namespace CategoryTheory
open MonoidalCategory ExactPairing
open scoped DaggerCategory
section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} {ι : Type*}

/-- The first two letters of a word are regrouped into a pair of letters. -/
private theorem letterPair_append (v : ι → (𝟙_ C ⟶ X)) {P Q : C} (x : P ⟶ X) (y : Q ⟶ X) {n : ℕ}
    (h : 2 + n = n + 2) (s : Fin (n + 1) → ι) :
    (ρ_ (P ⊗ Q)).inv ≫ (letterPair x y ⊗ₘ unitWord v n (Fin.tail s)) ≫ (tensorPowIso X h).hom =
      pairWord x y v (n + 1) 0 s := by
  have h₁ : 1 + n = n + 1 := Nat.add_comm 1 n
  rw [tensorPowIso_succ_hom X h h₁, tensorPowIso_succ_hom X h₁ (Nat.zero_add n), tensorPowIso_zero,
    pairWord, markWord_zero, letterPair]
  change (ρ_ (P ⊗ Q)).inv ≫ ((x ⊗ₘ y ≫ (ρ_ X).inv) ⊗ₘ unitWord v n (Fin.tail s)) ≫
    (α_ X (X ⊗ 𝟙_ C) (tensorPow X n)).hom ≫ X ◁ ((α_ X (𝟙_ C) (tensorPow X n)).hom ≫
      X ◁ (λ_ (tensorPow X n)).hom) = _
  monoidal

/-- An operator on the first two cells acts on a word through its two letters there. -/
private theorem comp_pairWord_zero_comp (v : ι → (𝟙_ C ⟶ X)) {B P Q P₁ Q₁ : C} {x : P ⟶ X}
    {y : Q ⟶ X} {x₁ : P₁ ⟶ X} {y₁ : Q₁ ⟶ X} {T : tensorPow X 2 ⟶ tensorPow X 2} {J : B ⟶ P ⊗ Q}
    {J₁ : B ⟶ P₁ ⊗ Q₁} (hT : J ≫ letterPair x y ≫ T = J₁ ≫ letterPair x₁ y₁) {n : ℕ}
    (h : 2 + n = n + 2) (s : Fin (n + 1) → ι) :
    J ≫ pairWord x y v (n + 1) 0 s ≫
        (tensorPowIso X h).inv ≫ T ▷ tensorPow X n ≫ (tensorPowIso X h).hom =
      J₁ ≫ pairWord x₁ y₁ v (n + 1) 0 s := by
  rw [← letterPair_append v x y h, ← letterPair_append v x₁ y₁ h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_whiskerRight_assoc]
  rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    whiskerRight_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc, hT]

/-- The word with the charged letter in the cell `0` as a pair of letters and unit letters. -/
private theorem markWord_zero_eq (v : ι → (𝟙_ C ⟶ X)) {b : C} (x : b ⟶ X) {n : ℕ}
    (w : Fin (n + 2) → ι) :
    markWord x v (n + 2) 0 w = (ρ_ b).inv ≫ pairWord x (v (w 1)) v (n + 1) 0 (Fin.tail w) := by
  rw [markWord_zero, pairWord, markWord_zero, unitWord_succ, unitors_inv_equal]
  rfl

/-- The word with the charged letter in the cell `1` as a pair of letters and unit letters. -/
private theorem markWord_one_eq (v : ι → (𝟙_ C ⟶ X)) {b : C} (x : b ⟶ X) {n : ℕ}
    (w : Fin (n + 2) → ι) :
    markWord x v (n + 2) (Fin.succ 0) w =
      (λ_ b).inv ≫ pairWord (v (w 0)) x v (n + 1) 0 (Fin.tail w) := rfl

/-- An operator behind the first letter acts on the second factor. -/
private theorem comp_tensorHom_whiskerLeft {B P Q Y Z : C} (u : B ⟶ P ⊗ Q) (x : P ⟶ X) (m : Q ⟶ Y)
    (F : Y ⟶ Z) : (u ≫ (x ⊗ₘ m)) ≫ X ◁ F = u ≫ (x ⊗ₘ m ≫ F) := by
  rw [Category.assoc, tensorHom_comp_whiskerLeft]

private theorem associator_whiskerLeftIso_conj {L Q D : C} (i : L ⊗ Q ≅ D) (S : Q ⟶ Q) :
    (α_ X L Q ≪≫ whiskerLeftIso X i).inv ≫ (X ⊗ L) ◁ S ≫
        (α_ X L Q ≪≫ whiskerLeftIso X i).hom =
      X ◁ (i.inv ≫ L ◁ S ≫ i.hom) := by
  simp

/-- An operator placed after `l + 1` cells is one placed after `l` cells, behind one cell. -/
private theorem tensorPowIso_succ_conj {l q M : ℕ} (h : l + 1 + q = M + 1) (h' : l + q = M)
    (S : tensorPow X q ⟶ tensorPow X q) :
    (tensorPowIso X h).inv ≫ tensorPow X (l + 1) ◁ S ≫ (tensorPowIso X h).hom =
      X ◁ ((tensorPowIso X h').inv ≫ tensorPow X l ◁ S ≫ (tensorPowIso X h').hom) :=
  associator_whiskerLeftIso_conj (tensorPowIso X h') S

/-- An operator placed after zero cells acts on the first cells. -/
private theorem tensorPowIso_zero_conj {k p M : ℕ} (h₀ : 0 + (k + p) = M) (h : k + p = M)
    (T : tensorPow X k ⟶ tensorPow X k) :
    (tensorPowIso X h₀).inv ≫ tensorPow X 0 ◁ ((tensorPowIso X rfl).inv ≫ T ▷ tensorPow X p ≫
        (tensorPowIso X rfl).hom) ≫ (tensorPowIso X h₀).hom =
      (tensorPowIso X h).inv ≫ T ▷ tensorPow X p ≫ (tensorPowIso X h).hom := by
  subst h
  rw [tensorPowIso_zero]
  change (λ_ _).inv ≫ 𝟙_ C ◁ _ ≫ (λ_ _).hom = _
  simp

/-- An operator that exchanges the charged letter and a unit letter moves the charged letter by one
cell. -/
private theorem markWord_castSucc_comp (v : ι → (𝟙_ C ⟶ X)) {c : C} (γ : c ⟶ X)
    {T : tensorPow X 2 ⟶ tensorPow X 2} {r l : ι}
    (hT : (ρ_ c).inv ≫ letterPair γ (v r) ≫ T = (λ_ c).inv ≫ letterPair (v l) γ) {M p : ℕ}
    (y : Fin M) (h : y + (2 + p) = M + 1) (w : Fin (M + 1) → ι) (hw : w y.succ = r) :
    markWord γ v (M + 1) y.castSucc w ≫ (tensorPowIso X h).inv ≫ tensorPow X y ◁
        ((tensorPowIso X rfl).inv ≫ T ▷ tensorPow X p ≫ (tensorPowIso X rfl).hom) ≫
          (tensorPowIso X h).hom =
      markWord γ v (M + 1) y.succ (Function.update w y.castSucc l) := by
  induction M with
  | zero => exact y.elim0
  | succ M ih =>
    cases y using Fin.cases with
    | zero =>
      obtain rfl : M = p := by simp at h; omega
      have e := tensorPowIso_zero_conj (X := X) h (Nat.add_comm 2 M) T
      refine (congrArg (markWord γ v (M + 2) 0 w ≫ ·) e).trans ?_
      have hw' : v (w 1) = v r := congrArg v hw
      rw [markWord_zero_eq, hw', Category.assoc, comp_pairWord_zero_comp v hT, markWord_one_eq]
      simp [Fin.tail_update_zero]
    | succ y =>
      have h' : (y : ℕ) + (2 + p) = M + 1 := by simp at h; omega
      have e := tensorPowIso_succ_conj (X := X) h h'
        ((tensorPowIso X rfl).inv ≫ T ▷ tensorPow X p ≫ (tensorPowIso X rfl).hom)
      refine (congrArg (markWord γ v (M + 2) y.succ.castSucc w ≫ ·) e).trans ?_
      rw [← Fin.succ_castSucc, markWord_succ, markWord_succ]
      refine (comp_tensorHom_whiskerLeft _ _ _ _).trans ?_
      rw [ih y h' (Fin.tail w) hw]
      congr 3
      simp

/-- A word of unit letters followed by one charged letter in the last cell. -/
private theorem unitWord_append_mark (v : ι → (𝟙_ C ⟶ X)) {c : C} (γ : c ⟶ X) {M : ℕ}
    (s : Fin (M + 1) → ι) :
    (λ_ c).inv ≫ (unitWord v M (Fin.init s) ⊗ₘ γ ≫ (ρ_ X).inv) ≫
        (tensorPowIso X (n := 1) rfl).hom = markWord γ v (M + 1) (Fin.last M) s := by
  have e := markWord_append_unit γ v (rfl : M + 1 = M + 1) 0 (Fin.init s) (fun _ ↦ s (Fin.last M))
  rw [markWord_one] at e
  refine e.trans ?_
  change markWord γ v (M + 1) (Fin.last M) (Fin.append (Fin.init s) fun _ ↦ s (Fin.last M)) = _
  rw [Fin.append_right_eq_snoc, Fin.snoc_init_self]

/-- Words of unit letters around a mark, regrouped with the charged letter in the last cell. -/
private theorem pair_append_mark (v : ι → (𝟙_ C ⟶ X)) {A c : C} (β : A ⟶ X) (γ : c ⟶ X) {M : ℕ}
    (s : Fin (M + 1) → ι) :
    ((ρ_ A).inv ≫ (β ⊗ₘ unitWord v M (Fin.init s)) ⊗ₘ γ) ≫
        (whiskerLeftIso (tensorPow X (M + 1)) (ρ_ X).symm ≪≫ tensorPowIso X (n := 1) rfl).hom =
      pairWord β γ v (M + 1) (Fin.last M) s := by
  rw [pairWord, ← unitWord_append_mark]
  change ((ρ_ A).inv ≫ (β ⊗ₘ unitWord v M (Fin.init s)) ⊗ₘ γ) ≫
    (X ⊗ tensorPow X M) ◁ (ρ_ X).inv ≫ (α_ X (tensorPow X M) (X ⊗ 𝟙_ C)).hom ≫
      X ◁ (tensorPowIso X (n := 1) rfl).hom = _
  monoidal

end Words

namespace Center

section Seam

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The inverse rotation carries the first of two charged letters to the last cell and bends the
morphism in front of the word. -/
private theorem ringRotation_symm_comp_pairWord (z : Center C) (hz : z.2.IsUnitary) (X X' : C)
    [ExactPairing X X'] [IsStandard X X'] {A c c' : C} [ExactPairing c c'] [IsStandard c c']
    {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) (β : A ⟶ X) (γ : c ⟶ X) {M : ℕ} (x : z.1 ⟶ c ⊗ A)
    (s t : Fin (M + 1) → ι) (hst : Fin.init s = Fin.tail t) :
    (ringRotation z X X' (M + 2)).symm (x ≫ pairWord γ β v (M + 1) 0 t) =
      bend ℂ z c c' A x ≫ pairWord β γ v (M + 1) (Fin.last M) s := by
  rw [ringRotation_succ_symm_apply, ← pair_append_mark, hst]
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  exact bend_comp_tensorHom_of z hz c c' X X' A _ x γ _

/-- The operator on the last cell and the cell `0` is the operator on the first two cells between a
rotation and its inverse. -/
private theorem arcOp_last_apply (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X'] {M : ℕ}
    (h : 2 + M = M + 2) (T : tensorPow X 2 ⟶ tensorPow X 2) (f : z.1 ⟶ tensorPow X (M + 2)) :
    arcOp z X X' h (M + 1 : ℕ) T f = (ringRotation z X X' (M + 2)).symm
      (ringRotation z X X' (M + 2) f ≫
        (tensorPowIso X h).inv ≫ T ▷ tensorPow X M ≫ (tensorPowIso X h).hom) := by
  have e : ((M + 1 : ℕ) : ℤ) = -1 + ((M + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [e, arcOp_add_length z hz a' X X', arcOp_apply, neg_neg, zpow_one, zpow_neg_one]
  rfl

/-- The rotation carries the last unit letter to the front of the mark. -/
private theorem ringRotation_comp_markWord_zero (z : Center C) (hz : z.2.IsUnitary) (X X' : C)
    [ExactPairing X X'] [IsStandard X X'] {b : C} {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) (β₀ : b ⟶ X)
    {M : ℕ} (g : z.1 ⟶ b) (w : Fin (M + 2) → ι) :
    ringRotation z X X' (M + 2) (g ≫ markWord β₀ v (M + 2) 0 w) =
      (g ≫ (λ_ b).inv) ≫ pairWord (v (w (Fin.last _))) β₀ v (M + 1) 0 (Fin.init w) := by
  have e := ringRotation_comp_markWord_castSucc z hz X X' β₀ v g (0 : Fin (M + 1)) w
  have hw : w ∘ (finRotate (M + 2)).symm = Fin.cons (w (Fin.last _)) (Fin.init w) := by
    rw [Equiv.comp_symm_eq]
    exact (Fin.snoc_init_self w).symm.trans (Fin.snoc_eq_cons_rotate _ _)
  rw [hw] at e
  rw [Category.assoc]
  exact e

/-- The operator on the last cell and the cell `0` acts on a state through the two letters that the
rotation brings to the first two cells. -/
private theorem arcOp_last_of_rotate (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X'] {ι : Type*}
    (v : ι → (𝟙_ C ⟶ X)) {P Q P₁ Q₁ : C} {x : P ⟶ X} {y : Q ⟶ X} {x₁ : P₁ ⟶ X} {y₁ : Q₁ ⟶ X}
    {T : tensorPow X 2 ⟶ tensorPow X 2} {J : z.1 ⟶ P ⊗ Q} {J₁ : z.1 ⟶ P₁ ⊗ Q₁}
    (hT : J ≫ letterPair x y ≫ T = J₁ ≫ letterPair x₁ y₁) {M : ℕ} (h : 2 + M = M + 2)
    (s : Fin (M + 1) → ι) (f : z.1 ⟶ tensorPow X (M + 2))
    (hf : ringRotation z X X' (M + 2) f = J ≫ pairWord x y v (M + 1) 0 s) :
    arcOp z X X' h (M + 1 : ℕ) T f =
      (ringRotation z X X' (M + 2)).symm (J₁ ≫ pairWord x₁ y₁ v (M + 1) 0 s) := by
  rw [arcOp_last_apply z hz a', hf, Category.assoc, comp_pairWord_zero_comp v hT]

/-- The rotation of a pair across the seam. -/
private theorem ringRotation_comp_pairWord_last (z : Center C) (hz : z.2.IsUnitary) (X X' : C)
    [ExactPairing X X'] [IsStandard X X'] {A c c' : C} [ExactPairing c c'] [IsStandard c c']
    {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) (β : A ⟶ X) (γ : c ⟶ X) {M : ℕ} (u : z.1 ⟶ A ⊗ c)
    (s t : Fin (M + 1) → ι) (hst : Fin.init s = Fin.tail t) :
    ringRotation z X X' (M + 2) (u ≫ pairWord β γ v (M + 1) (Fin.last M) s) =
      (bendEquiv z c c' A).symm u ≫ pairWord γ β v (M + 1) 0 t := by
  rw [← LinearEquiv.eq_symm_apply, ringRotation_symm_comp_pairWord (c' := c') z hz X X' v β γ _
      s t hst,
    ← bendEquiv_apply, LinearEquiv.apply_symm_apply]

end Seam

end Center

/-- Words with a mark and a moving letter are orthogonal unless the moving letter is in the same
cell and the unit letters agree. `module: probe-seam.inner` -/
theorem pairWord_comp_dagger {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {A A₁ c c₁ X : C} {ι : Type*} [DecidableEq ι] (β : A ⟶ X) (β₁ : A₁ ⟶ X) (γ : c ⟶ X)
    (γ₁ : c₁ ⟶ X) {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v)
    (hγ : ∀ i, γ ≫ (v i)† = 0) (hγ₁ : ∀ i, v i ≫ γ₁† = 0)
    (M : ℕ) (y y₁ : Fin M) (w w₁ : Fin M → ι) :
    pairWord β γ v M y w ≫ (pairWord β₁ γ₁ v M y₁ w₁)† =
      if y = y₁ ∧ ∀ i, i ≠ y → w i = w₁ i then (β ≫ β₁†) ⊗ₘ (γ ≫ γ₁†) else 0 := by
  change (β ⊗ₘ markWord γ v M y w) ≫ (β₁ ⊗ₘ markWord γ₁ v M y₁ w₁)† = _
  rw [DaggerCategory.dagger_tensorHom, tensorHom_comp_tensorHom,
    Center.markWord_comp_dagger γ γ₁ hv hγ hγ₁]
  split_ifs <;> simp

namespace Center

/-- An operator on the cells `0` and `1` that splits the charged letter into a pair emits the moving
letter to the right of the mark. `module: probe-seam.emit` -/
theorem arcOp_zero_comp_markWord_of_emit {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (X X' : C) [ExactPairing X X'] {A b c : C} {ι : Type*} (v : ι → (𝟙_ C ⟶ X))
    {M : ℕ}
    (β : A ⟶ X) (β₀ : b ⟶ X) (γ : c ⟶ X) (T : tensorPow X 2 ⟶ tensorPow X 2) (r : ι) (K : b ⟶ A ⊗ c)
    (hT : (ρ_ b).inv ≫ letterPair β₀ (v r) ≫ T = K ≫ letterPair β γ) (h : 2 + M = M + 2)
    (g : z.1 ⟶ b) (w : Fin (M + 2) → ι) (hw : w 1 = r) :
    arcOp z X X' h 0 T (g ≫ markWord β₀ v (M + 2) 0 w) =
      (g ≫ K) ≫ pairWord β γ v (M + 1) 0 (Fin.tail w) := by
  subst hw
  rw [arcOp_zero_start, Linear.rightComp_apply, markWord_zero_eq]
  simp only [Category.assoc]
  rw [comp_pairWord_zero_comp v (by simpa only [Category.assoc] using hT)]

/-- An operator that exchanges the moving letter with a unit letter moves it by one cell, as long as
its arc avoids the mark. `module: probe-seam.step` -/
theorem arcOp_comp_pairWord_castSucc {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (X X' : C) [ExactPairing X X'] {A c : C} {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) {M : ℕ}
    (β : A ⟶ X) (γ : c ⟶ X) (T : tensorPow X 2 ⟶ tensorPow X 2) (r l : ι)
    (hT : (ρ_ c).inv ≫ letterPair γ (v r) ≫ T = (λ_ c).inv ≫ letterPair (v l) γ) (h : 2 + M = M + 2)
    (u : z.1 ⟶ A ⊗ c) (y : Fin M) (w : Fin (M + 1) → ι) (hw : w y.succ = r) :
    arcOp z X X' h (y + 1 : ℕ) T (u ≫ pairWord β γ v (M + 1) y.castSucc w) =
      u ≫ pairWord β γ v (M + 1) y.succ (Function.update w y.castSucc l) := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt y.isLt
  have h' : (y : ℕ) + (2 + p) = M + 1 := by omega
  rw [arcOp_natCast z X X' h (p := p) (by omega), Linear.rightComp_apply,
    tensorPowIso_succ_conj _ h', pairWord, pairWord,
    ← markWord_castSucc_comp v γ hT y h' w hw]
  exact comp_tensorHom_whiskerLeft _ _ _ _

/-- An operator on the last cell and the cell `0` that splits the charged letter into a pair emits
the moving letter across the seam. The morphism in front of the word is bent by the puncture, and no
other factor appears. `module: probe-seam.wrap` -/
theorem arcOp_last_comp_markWord {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing X X'] [IsStandard X X']
    {A b c c' : C} [ExactPairing c c'] [IsStandard c c'] {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) {M : ℕ}
    (β : A ⟶ X) (β₀ : b ⟶ X) (γ : c ⟶ X) (T : tensorPow X 2 ⟶ tensorPow X 2) (l : ι) (K : b ⟶ c ⊗ A)
    (hT : (λ_ b).inv ≫ letterPair (v l) β₀ ≫ T = K ≫ letterPair γ β) (h : 2 + M = M + 2)
    (g : z.1 ⟶ b) (w : Fin (M + 2) → ι) (hw : w (Fin.last _) = l) :
    arcOp z X X' h (M + 1 : ℕ) T (g ≫ markWord β₀ v (M + 2) 0 w) =
      bend ℂ z c c' A (g ≫ K) ≫ pairWord β γ v (M + 1) (Fin.last M) (Fin.tail w) := by
  subst hw
  rw [arcOp_last_of_rotate z hz a' X X' v (x₁ := γ) (y₁ := β) (J₁ := g ≫ K)
      (by simp only [Category.assoc, hT]) h _ _
      (ringRotation_comp_markWord_zero z hz X X' v β₀ g w),
    ringRotation_symm_comp_pairWord (c' := c') z hz X X' v β γ _ (Fin.tail w) (Fin.init w) rfl]

/-- An operator on the pair of the moving letter in the last cell and the mark in the cell `0` acts
in front of the word between the bend map and its inverse. `module: probe-seam.wrap_pair` -/
theorem arcOp_last_comp_pairWord {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing X X'] [IsStandard X X']
    {A A₁ c c' c₁ c₁' : C} [ExactPairing c c'] [IsStandard c c'] [ExactPairing c₁ c₁']
    [IsStandard c₁ c₁']
    {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) {M : ℕ} (β : A ⟶ X) (β₁ : A₁ ⟶ X) (γ : c ⟶ X) (γ₁ : c₁ ⟶ X)
    (T : tensorPow X 2 ⟶ tensorPow X 2) (S : c ⊗ A ⟶ c₁ ⊗ A₁)
    (hT : letterPair γ β ≫ T = S ≫ letterPair γ₁ β₁) (h : 2 + M = M + 2)
    (u : z.1 ⟶ A ⊗ c) (w : Fin (M + 1) → ι) :
    arcOp z X X' h (M + 1 : ℕ) T (u ≫ pairWord β γ v (M + 1) (Fin.last M) w) =
      bend ℂ z c₁ c₁' A₁ ((bendEquiv z c c' A).symm u ≫ S) ≫
        pairWord β₁ γ₁ v (M + 1) (Fin.last M) w := by
  let t : Fin (M + 1) → ι := Fin.cons (w 0) (Fin.init w)
  have ht : Fin.init w = Fin.tail t := rfl
  rw [arcOp_last_of_rotate z hz a' X X' v
      (x₁ := γ₁) (y₁ := β₁) (J₁ := (bendEquiv z c c' A).symm u ≫ S)
      (by simp only [Category.assoc, hT]) h _ _
      (ringRotation_comp_pairWord_last (c' := c') z hz X X' v β γ u w t ht),
    ringRotation_symm_comp_pairWord (c' := c₁') z hz X X' v β₁ γ₁ _ w t ht]

/-- An operator on the last cell and the cell `0` that fuses the pair into one charged letter
absorbs the moving letter across the seam. `module: probe-seam.absorb` -/
theorem arcOp_last_comp_pairWord_of_absorb {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing X X'] [IsStandard X X']
    {A b c c' : C} [ExactPairing c c'] [IsStandard c c'] {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) {M : ℕ}
    (β : A ⟶ X) (β₀ : b ⟶ X) (γ : c ⟶ X) (T : tensorPow X 2 ⟶ tensorPow X 2) (l : ι) (S : c ⊗ A ⟶ b)
    (hT : letterPair γ β ≫ T = S ≫ (λ_ b).inv ≫ letterPair (v l) β₀) (h : 2 + M = M + 2)
    (u : z.1 ⟶ A ⊗ c) (w : Fin (M + 2) → ι) (hw : w (Fin.last _) = l) :
    arcOp z X X' h (M + 1 : ℕ) T (u ≫ pairWord β γ v (M + 1) (Fin.last M) (Fin.tail w)) =
      ((bendEquiv z c c' A).symm u ≫ S) ≫ markWord β₀ v (M + 2) 0 w := by
  subst hw
  rw [arcOp_last_of_rotate z hz a' X X' v
      (x₁ := v (w (Fin.last _))) (y₁ := β₀)
      (J₁ := ((bendEquiv z c c' A).symm u ≫ S) ≫ (λ_ b).inv)
      (by simp only [Category.assoc, hT]) h _ _
      (ringRotation_comp_pairWord_last (c' := c') z hz X X' v β γ u (Fin.tail w) (Fin.init w) rfl),
    LinearEquiv.symm_apply_eq, ringRotation_comp_markWord_zero z hz]

/-- Emission by an isometry, to the right of the mark or across the seam, preserves the trace form.
`module: probe-seam.isometric` -/
theorem traceForm_comp_isometry_and_bend {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    {A b c c' : C} [ExactPairing c c'] [IsStandard c c'] (f g : z.1 ⟶ b) :
    (∀ K : b ⟶ A ⊗ c, K ≫ K† = 𝟙 b → traceForm a' (f ≫ K) (g ≫ K) = traceForm a' f g) ∧
    ∀ K : b ⟶ c ⊗ A, K ≫ K† = 𝟙 b →
      traceForm a' (bend ℂ z c c' A (f ≫ K)) (bend ℂ z c c' A (g ≫ K)) = traceForm a' f g := by
  have key {W : C} (K : b ⟶ W) (hK : K ≫ K† = 𝟙 b) :
      traceForm a' (f ≫ K) (g ≫ K) = traceForm a' f g := by
    rw [traceForm, traceForm, DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hK]
  exact ⟨key, fun K hK ↦ ((bend_unitary z hz a' c c' A).2 _ _).trans (key K hK)⟩

end Center

end CategoryTheory
