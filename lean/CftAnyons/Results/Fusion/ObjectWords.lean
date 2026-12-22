/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Results.Carrier.OneMarkRotation
public import CftAnyons.Results.Fusion.BendUnitary
public import CftAnyons.Results.Fusion.StandardDuals

/-!
# Words of letters that carry objects, on the line and on the ring

Module `object-words`. The word of the letters `v i : A i ⟶ X` is a morphism from the object of the
word to a tensor power of `X`. This file describes how words are cut, relabelled, compared with the
words with one charged letter, rotated, and changed by an operator on an arc. In every result the
regrouping of the objects is a unitary that is chosen before the letters.

## Main results

* `CategoryTheory.IsObjectCopies.objectWord`: words of orthonormal copies are orthonormal copies.
* `CategoryTheory.exists_objectWord_split`: cutting a word in two.
* `CategoryTheory.exists_objectWord_relabel`: changing the object of every cell.
* `CategoryTheory.exists_objectWord_eq_markWord`,
  `CategoryTheory.exists_objectWord_eq_mark_tensor_markWord`: words with one or two charged letters.
* `CategoryTheory.Center.exists_ringRotation_comp_objectWord`: the rotation of the ring.
* `CategoryTheory.Center.arcOp_comp_objectWord`: an operator on an arc of cells.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

/-- The words of orthonormal copies are orthonormal copies of the objects of the words.
`module: object-words.inner` -/
theorem IsObjectCopies.objectWord {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [DaggerCategory C] [DaggerMonoidal C] {ι : Type*}
    {A : ι → C} {X : C} (v : ∀ i, A i ⟶ X) (hv : IsObjectCopies v) (M : ℕ) :
    IsObjectCopies (fun w : Fin M → ι ↦ objectWord M fun i ↦ v (w i)) := by
  induction M with
  | zero =>
    refine ⟨fun w ↦ ?_, fun w x h ↦ absurd (Subsingleton.elim w x) h⟩
    change 𝟙 (𝟙_ C) ≫ (𝟙 (𝟙_ C))† = 𝟙 (𝟙_ C)
    simp
  | succ M ih =>
    have key (w x : Fin (M + 1) → ι) :
        CategoryTheory.objectWord (M + 1) (fun i ↦ v (w i)) ≫
            (CategoryTheory.objectWord (M + 1) fun i ↦ v (x i))† =
          (v (w 0) ≫ (v (x 0))†) ⊗ₘ
            (CategoryTheory.objectWord M (fun i ↦ v (Fin.tail w i)) ≫
              (CategoryTheory.objectWord M fun i ↦ v (Fin.tail x i))†) := by
      rw [← tensorHom_comp_tensorHom, ← DaggerCategory.dagger_tensorHom]
      rfl
    refine ⟨fun w ↦ ?_, fun w x h ↦ ?_⟩
    · rw [key, hv.1, ih.1, id_tensorHom_id]
      rfl
    · rw [key]
      by_cases h₀ : w 0 = x 0
      · have ht : Fin.tail w ≠ Fin.tail x := fun ht ↦ h <| by
          rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail x, h₀, ht]
        rw [ih.2 _ _ ht, MonoidalPreadditive.tensor_zero]
        rfl
      · rw [hv.2 _ _ h₀, MonoidalPreadditive.zero_tensor]
        rfl

section Line

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C] [DaggerMonoidal C]

/-- The cut of a word, with the inclusions of the two groups of cells given by their values. -/
private theorem exists_objectWord_split_aux {k n M : ℕ} (h : k + n = M) (A : Fin M → C)
    (a : Fin k → Fin M) (b : Fin n → Fin M) (ha : ∀ i, (a i : ℕ) = i)
    (hb : ∀ i, (b i : ℕ) = k + i) :
    ∃ E : wordObj k (fun i ↦ A (a i)) ⊗ wordObj n (fun i ↦ A (b i)) ≅ wordObj M A,
      E.IsUnitary ∧ ∀ {X : C} (v : ∀ i, A i ⟶ X),
        (objectWord k (fun i ↦ v (a i)) ⊗ₘ objectWord n (fun i ↦ v (b i))) ≫
          (tensorPowIso X h).hom = E.hom ≫ objectWord M v := by
  induction k generalizing M with
  | zero =>
    obtain rfl : n = M := by omega
    obtain rfl : b = id := funext fun i ↦ Fin.ext (by simp [hb])
    refine ⟨λ_ (wordObj n A), DaggerMonoidal.leftUnitor_isUnitary _, fun {X} v ↦ ?_⟩
    rw [tensorPowIso_zero]
    change (𝟙 (𝟙_ C) ⊗ₘ objectWord n v) ≫ (λ_ (tensorPow X n)).hom = _
    rw [id_tensorHom, leftUnitor_naturality]
    rfl
  | succ k ih =>
    obtain ⟨M, rfl⟩ : ∃ L, M = L + 1 := ⟨k + n, by omega⟩
    have h' : k + n = M := by omega
    obtain rfl : a = Fin.cons 0 fun i ↦ (Fin.cast h' (Fin.castAdd n i)).succ := by
      funext i
      cases i using Fin.cases <;> exact Fin.ext (by simp [ha])
    obtain rfl : b = fun i ↦ (Fin.cast h' (Fin.natAdd k i)).succ :=
      funext fun i ↦ Fin.ext (by simp [hb]; omega)
    obtain ⟨E, hE, hEv⟩ := ih h' (Fin.tail A) (fun i ↦ Fin.cast h' (Fin.castAdd n i))
      (fun i ↦ Fin.cast h' (Fin.natAdd k i)) (fun _ ↦ rfl) fun _ ↦ rfl
    refine ⟨α_ _ _ _ ≪≫ whiskerLeftIso (A 0) E,
      (DaggerMonoidal.associator_isUnitary _ _ _).trans (hE.whiskerLeft _), fun {X} v ↦ ?_⟩
    rw [tensorPowIso_succ_hom X h h']
    change ((v 0 ⊗ₘ objectWord k fun i ↦ Fin.tail v (Fin.cast h' (Fin.castAdd n i))) ⊗ₘ
        objectWord n fun i ↦ Fin.tail v (Fin.cast h' (Fin.natAdd k i))) ≫
        (α_ X (tensorPow X k) (tensorPow X n)).hom ≫ X ◁ (tensorPowIso X h').hom =
      ((α_ _ _ _).hom ≫ A 0 ◁ E.hom) ≫ (v 0 ⊗ₘ objectWord M (Fin.tail v))
    rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft, Category.assoc,
      whiskerLeft_comp_tensorHom]
    exact congrArg (fun t ↦ (α_ _ _ _).hom ≫ (v 0 ⊗ₘ t)) (hEv (Fin.tail v))

end Line

/-- A word is cut in two: the tensor product of the words of the first `k` and the last `n` cells is
the whole word up to a unitary that does not depend on the letters. `module: object-words.split` -/
theorem exists_objectWord_split {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] [DaggerMonoidal C] {k n M : ℕ} (h : k + n = M) (A : Fin M → C) :
    ∃ E : wordObj k (fun i ↦ A (Fin.cast h (Fin.castAdd n i))) ⊗
        wordObj n (fun i ↦ A (Fin.cast h (Fin.natAdd k i))) ≅ wordObj M A,
      E.IsUnitary ∧ ∀ {X : C} (v : ∀ i, A i ⟶ X),
        (objectWord k (fun i ↦ v (Fin.cast h (Fin.castAdd n i))) ⊗ₘ
            objectWord n (fun i ↦ v (Fin.cast h (Fin.natAdd k i)))) ≫ (tensorPowIso X h).hom =
          E.hom ≫ objectWord M v :=
  exists_objectWord_split_aux h A _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- Morphisms `e i` between the objects of the cells give one morphism between the objects of the
words. It is an isometry or a coisometry if all `e i` are. `module: object-words.relabel` -/
theorem exists_objectWord_relabel {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] [DaggerMonoidal C] {M : ℕ} {A B : Fin M → C} (e : ∀ i, A i ⟶ B i) :
    ∃ E : wordObj M A ⟶ wordObj M B,
      ((∀ i, e i ≫ (e i)† = 𝟙 _) → E ≫ E† = 𝟙 _) ∧ ((∀ i, (e i)† ≫ e i = 𝟙 _) → E† ≫ E = 𝟙 _) ∧
      ∀ {X : C} (v : ∀ i, B i ⟶ X),
        objectWord M (fun i ↦ e i ≫ v i) = E ≫ objectWord M v := by
  induction M with
  | zero =>
    have h : 𝟙 (𝟙_ C) ≫ (𝟙 (𝟙_ C))† = 𝟙 (𝟙_ C) := by simp
    have h' : (𝟙 (𝟙_ C))† ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) := by simp
    exact ⟨𝟙 (𝟙_ C), fun _ ↦ h, fun _ ↦ h', fun _ ↦ (Category.id_comp _).symm⟩
  | succ M ih =>
    obtain ⟨E, hE, hE', hEv⟩ := ih (A := Fin.tail A) (B := Fin.tail B) fun i ↦ e i.succ
    refine ⟨e 0 ⊗ₘ E, fun h ↦ ?_, fun h ↦ ?_, fun {X} v ↦ ?_⟩
    · change (e 0 ⊗ₘ E) ≫ (e 0 ⊗ₘ E)† = 𝟙 (A 0 ⊗ wordObj M (Fin.tail A))
      rw [DaggerCategory.dagger_tensorHom, tensorHom_comp_tensorHom, h 0, hE fun i ↦ h i.succ,
        id_tensorHom_id]
    · change (e 0 ⊗ₘ E)† ≫ (e 0 ⊗ₘ E) = 𝟙 (B 0 ⊗ wordObj M (Fin.tail B))
      rw [DaggerCategory.dagger_tensorHom, tensorHom_comp_tensorHom, h 0, hE' fun i ↦ h i.succ,
        id_tensorHom_id]
    · change ((e 0 ≫ v 0) ⊗ₘ objectWord M fun i ↦ e i.succ ≫ Fin.tail v i) =
        (e 0 ⊗ₘ E) ≫ (v 0 ⊗ₘ objectWord M (Fin.tail v))
      rw [tensorHom_comp_tensorHom]
      exact congrArg ((e 0 ≫ v 0) ⊗ₘ ·) (hEv (Fin.tail v))

section Marks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A first factor that passes through the unit is absorbed by the left unitor. -/
private theorem tensorHom_comp_eq_leftUnitor {A B D X Y : C} (e : A ⟶ 𝟙_ C) (a : 𝟙_ C ⟶ X)
    (E : B ⟶ D) (b : D ⟶ Y) :
    ((e ≫ a) ⊗ₘ (E ≫ b)) = ((e ⊗ₘ E) ≫ (λ_ D).hom) ≫ (λ_ D).inv ≫ (a ⊗ₘ b) := by simp

/-- A second factor that passes through the unit is absorbed by the right unitor. -/
private theorem tensorHom_comp_eq_rightUnitor {A B X Y : C} (a : A ⟶ X) (E : B ⟶ 𝟙_ C)
    (b : 𝟙_ C ⟶ Y) :
    (a ⊗ₘ (E ≫ b)) = (A ◁ E ≫ (ρ_ A).hom) ≫ (ρ_ A).inv ≫ (a ⊗ₘ b) := by
  simp [whiskerLeft_comp_tensorHom]

variable [DaggerCategory C] [DaggerMonoidal C]

/-- If every object is unitarily the unit, the word is a word of unit letters. -/
private theorem exists_objectWord_eq_unitWord {J : Type*} {M : ℕ} (A : Fin M → C) (q : Fin M → J)
    (e : ∀ i, A i ≅ 𝟙_ C) (he : ∀ i, (e i).IsUnitary) :
    ∃ E : wordObj M A ≅ 𝟙_ C, E.IsUnitary ∧ ∀ {X : C} (v : ∀ i, A i ⟶ X) (u : J → (𝟙_ C ⟶ X)),
      (∀ i, v i = (e i).hom ≫ u (q i)) → objectWord M v = E.hom ≫ unitWord u M q := by
  induction M with
  | zero => exact ⟨Iso.refl _, .refl _, fun _ _ _ ↦ (Category.id_comp _).symm⟩
  | succ M ih =>
    obtain ⟨E, hE, hEv⟩ := ih (Fin.tail A) (Fin.tail q) (fun i ↦ e i.succ) fun i ↦ he i.succ
    refine ⟨(e 0 ⊗ᵢ E) ≪≫ λ_ (𝟙_ C),
      ((he 0).tensorIso hE).trans (DaggerMonoidal.leftUnitor_isUnitary _), fun {X} v u h ↦ ?_⟩
    exact (congrArg₂ (· ⊗ₘ ·) (h 0) (hEv (Fin.tail v) u fun i ↦ h i.succ)).trans
      (tensorHom_comp_eq_leftUnitor _ _ _ _)

/-- If every object except the one in the cell `j` is unitarily the unit, the word is a word with
one charged letter. The unit letters are read along any word `q`. -/
private theorem exists_objectWord_eq_markWord_aux {J : Type*} {M : ℕ} (A : Fin M → C)
    (q : Fin M → J) (j : Fin M) (e : ∀ i, i ≠ j → (A i ≅ 𝟙_ C))
    (he : ∀ i h, (e i h).IsUnitary) :
    ∃ E : wordObj M A ≅ A j, E.IsUnitary ∧ ∀ {X : C} (v : ∀ i, A i ⟶ X) (u : J → (𝟙_ C ⟶ X)),
      (∀ i h, v i = (e i h).hom ≫ u (q i)) → objectWord M v = E.hom ≫ markWord (v j) u M j q := by
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    cases j using Fin.cases with
    | zero =>
      obtain ⟨E, hE, hEv⟩ := exists_objectWord_eq_unitWord (Fin.tail A) (Fin.tail q)
        (fun i ↦ e i.succ i.succ_ne_zero) fun i ↦ he _ _
      refine ⟨whiskerLeftIso (A 0) E ≪≫ ρ_ (A 0),
        (hE.whiskerLeft _).trans (DaggerMonoidal.rightUnitor_isUnitary _), fun {X} v u h ↦ ?_⟩
      exact (congrArg (v 0 ⊗ₘ ·) (hEv (Fin.tail v) u fun i ↦ h i.succ i.succ_ne_zero)).trans
        (tensorHom_comp_eq_rightUnitor _ _ _)
    | succ j =>
      obtain ⟨E, hE, hEv⟩ := ih (Fin.tail A) (Fin.tail q) j
        (fun i h ↦ e i.succ fun h' ↦ h (Fin.succ_injective _ h')) fun i h ↦ he _ _
      have h₀ : (0 : Fin (M + 1)) ≠ j.succ := j.succ_ne_zero.symm
      refine ⟨(e 0 h₀ ⊗ᵢ E) ≪≫ λ_ (A j.succ),
        ((he 0 h₀).tensorIso hE).trans (DaggerMonoidal.leftUnitor_isUnitary _),
        fun {X} v u h ↦ ?_⟩
      exact (congrArg₂ (· ⊗ₘ ·) (h 0 h₀) (hEv (Fin.tail v) u fun i hi ↦ h i.succ _)).trans
        (tensorHom_comp_eq_leftUnitor _ _ _ _)

end Marks

/-- A word whose objects are the unit except in the cell `j` is, up to a unitary, the word with the
charged letter `v j` in the cell `j`. `module: object-words.one_mark` -/
theorem exists_objectWord_eq_markWord {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [DaggerCategory C] [DaggerMonoidal C] {M : ℕ} (A : Fin M → C) (j : Fin M)
    (hA : ∀ i, i ≠ j → A i = 𝟙_ C) :
    ∃ E : wordObj M A ≅ A j, E.IsUnitary ∧ ∀ {X : C} (v : ∀ i, A i ⟶ X),
      objectWord M v =
        E.hom ≫ markWord (v j) (fun i ↦ if h : i = j then 0 else eqToHom (hA i h).symm ≫ v i)
          M j id := by
  have hu {B D : C} (h : B = D) : (eqToIso h).IsUnitary := by
    subst h
    exact .refl _
  obtain ⟨E, hE, hEv⟩ := exists_objectWord_eq_markWord_aux A id j (fun i h ↦ eqToIso (hA i h))
    fun i h ↦ hu _
  exact ⟨E, hE, fun v ↦ hEv v _ fun i h ↦ by simp [h]⟩

/-- A word whose objects are the unit except in the first cell and in the cell `y + 1` is, up to a
unitary, the first letter times a word with one charged letter. `module: object-words.two_marks` -/
theorem exists_objectWord_eq_mark_tensor_markWord {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [DaggerCategory C] [DaggerMonoidal C] {M : ℕ} (A : Fin (M + 1) → C)
    (y : Fin M) (hA : ∀ i, i ≠ y → A i.succ = 𝟙_ C) :
    ∃ E : wordObj (M + 1) A ≅ A 0 ⊗ A y.succ, E.IsUnitary ∧ ∀ {X : C} (v : ∀ i, A i ⟶ X),
      objectWord (M + 1) v = E.hom ≫ (v 0 ⊗ₘ
        markWord (v y.succ) (fun i ↦ if h : i = y then 0 else eqToHom (hA i h).symm ≫ v i.succ)
          M y id) := by
  obtain ⟨E, hE, hEv⟩ := exists_objectWord_eq_markWord (Fin.tail A) y hA
  exact ⟨whiskerLeftIso (A 0) E, hE.whiskerLeft _, fun v ↦
    (congrArg (v 0 ⊗ₘ ·) (hEv (Fin.tail v))).trans (whiskerLeft_comp_tensorHom _ _ _).symm⟩

namespace Center

open ExactPairing

/-- The inverse of the rotation as a permutation puts the last cell first. -/
private theorem finRotate_symm_eq_cons (M : ℕ) :
    ⇑(finRotate (M + 1)).symm = Fin.cons (Fin.last M) Fin.castSucc := by
  funext i
  rw [Equiv.symm_apply_eq]
  cases i using Fin.cases <;> simp

/-- A regrouping with a terminal unit, moved past the letters. -/
private theorem tensorHom_comp_regroup {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {V V' B X P Q : C} (a : V ⟶ V') (b : B ⟶ X) (r : V' ⊗ X ⊗ 𝟙_ C ⟶ P) (E : V ⊗ B ⊗ 𝟙_ C ⟶ Q)
    (w : Q ⟶ P) (h : (a ⊗ₘ (b ⊗ₘ 𝟙 (𝟙_ C))) ≫ r = E ≫ w) :
    (a ⊗ₘ b) ≫ V' ◁ (ρ_ X).inv ≫ r = (V ◁ (ρ_ B).inv ≫ E) ≫ w := by
  rw [Category.assoc, ← h, tensorHom_comp_whiskerLeft_assoc, whiskerLeft_comp_tensorHom_assoc,
    tensorHom_id, rightUnitor_inv_naturality]

/-- The rotation of words, for the cyclic permutation written with `Fin.cons`. -/
private theorem exists_ringRotation_comp_objectWord_aux {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
    [IsUnitaryFusionCategory C] (z : Center C) (hz : z.2.IsUnitary) {M : ℕ} (A : Fin (M + 1) → C)
    (σ : Fin (M + 1) → Fin (M + 1)) (hσ : σ = Fin.cons (Fin.last M) Fin.castSucc) :
    ∃ R : (z.1 ⟶ wordObj (M + 1) A) ≃ₗ[ℂ] (z.1 ⟶ wordObj (M + 1) fun i ↦ A (σ i)),
      (∀ (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] (f g),
        traceForm a' (R f) (R g) = traceForm a' f g) ∧
      ∀ (X X' : C) [ExactPairing X X'] [IsStandard X X'] (v : ∀ i, A i ⟶ X) (f),
        ringRotation z X X' (M + 1) (f ≫ objectWord (M + 1) v) =
          R f ≫ objectWord (M + 1) fun i ↦ v (σ i) := by
  subst hσ
  obtain ⟨B', _, _⟩ := hasStandardDuals (C := C) (A (Fin.last M))
  obtain ⟨E, hE, hEv⟩ := exists_objectWord_split (rfl : M + 1 = M + 1) A
  let V := wordObj M fun i ↦ A i.castSucc
  let W : V ⊗ A (Fin.last M) ≅ wordObj (M + 1) A := whiskerLeftIso V (ρ_ _).symm ≪≫ E
  have hW : W.IsUnitary := ((DaggerMonoidal.rightUnitor_isUnitary _).symm.whiskerLeft _).trans hE
  let Φ : (z.1 ⟶ A (Fin.last M) ⊗ V) ≃ₗ[ℂ] (z.1 ⟶ wordObj (M + 1) A) :=
    bendEquiv z (A (Fin.last M)) B' V ≪≫ₗ Linear.homCongr ℂ (Iso.refl z.1) W
  have hΦ (g) : Φ g = bend ℂ z (A (Fin.last M)) B' V g ≫ W.hom := by
    change (𝟙 _ ≫ bend ℂ z (A (Fin.last M)) B' V g) ≫ _ = _
    rw [Category.id_comp]
  refine ⟨Φ.symm, fun a' _ _ f g ↦ ?_, fun X X' _ _ v f ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := Φ.surjective f
    obtain ⟨g, rfl⟩ := Φ.surjective g
    refine (congrArg₂ (traceForm a') (Φ.symm_apply_apply f) (Φ.symm_apply_apply g)).trans ?_
    rw [hΦ, hΦ, traceForm_comp_hom a' hW, (bend_unitary z hz a' _ B' V).2]
  · obtain ⟨g, rfl⟩ := Φ.surjective f
    let v' : V ⟶ tensorPow X M := objectWord M fun i ↦ v i.castSucc
    have key : (ringRotation z X X' (M + 1)).symm (g ≫ (v (Fin.last M) ⊗ₘ v')) =
        Φ g ≫ objectWord (M + 1) v := by
      rw [ringRotation_succ_symm_apply, hΦ]
      refine (congrArg (· ≫ _)
        (bend_comp_tensorHom_of z hz _ B' X X' _ _ g (v (Fin.last M)) v')).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (bend ℂ z _ B' V g ≫ ·)
        (tensorHom_comp_regroup v' (v (Fin.last M)) _ _ _ (hEv v))).trans
          (Category.assoc _ _ _).symm)
    refine (congrArg _ key.symm).trans (((ringRotation z X X' (M + 1)).apply_symm_apply _).trans ?_)
    exact congrArg (· ≫ (v (Fin.last M) ⊗ₘ v')) (Φ.symm_apply_apply g).symm

/-- The rotation of the ring moves the last letter of a word to the front. On the coefficients it is
a linear bijection that preserves the trace form and does not depend on the letters.
`module: object-words.rotate` -/
theorem exists_ringRotation_comp_objectWord {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (z : Center C)
    (hz : z.2.IsUnitary) {M : ℕ} (A : Fin (M + 1) → C) :
    ∃ R : (z.1 ⟶ wordObj (M + 1) A) ≃ₗ[ℂ]
        (z.1 ⟶ wordObj (M + 1) fun i ↦ A ((finRotate (M + 1)).symm i)),
      (∀ (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] (f g),
        traceForm a' (R f) (R g) = traceForm a' f g) ∧
      ∀ (X X' : C) [ExactPairing X X'] [IsStandard X X'] (v : ∀ i, A i ⟶ X) (f),
        Center.ringRotation z X X' (M + 1) (f ≫ objectWord (M + 1) v) =
          R f ≫ objectWord (M + 1) fun i ↦ v ((finRotate (M + 1)).symm i) :=
  exists_ringRotation_comp_objectWord_aux z hz A _ (finRotate_symm_eq_cons M)

/-- An operator on an arc of `k` cells that maps the word of the arc to a sum of words does the same
on the ring, at every start of the arc. `module: object-words.arc` -/
theorem arcOp_comp_objectWord {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (z : Center C) (X X' : C)
    [ExactPairing X X'] {ι : Type*} [Fintype ι] {k n M : ℕ} (h : k + n = M)
    {A : Fin k → C} (v : ∀ i, A i ⟶ X) {A' : ι → Fin k → C} (v' : ∀ s i, A' s i ⟶ X)
    {B : Fin n → C} (r : ∀ i, B i ⟶ X) (T : tensorPow X k ⟶ tensorPow X k)
    (t : ∀ s, wordObj k A ⟶ wordObj k (A' s))
    (hT : objectWord k v ≫ T = ∑ s, t s ≫ objectWord k (v' s)) (l : ℤ)
    (f : z.1 ⟶ wordObj k A ⊗ wordObj n B) :
    Center.arcOp z X X' h l T ((Center.ringRotation z X X' M ^ l)
        (f ≫ (objectWord k v ⊗ₘ objectWord n r) ≫ (tensorPowIso X h).hom)) =
      ∑ s, (Center.ringRotation z X X' M ^ l)
        (f ≫ t s ▷ wordObj n B ≫ (objectWord k (v' s) ⊗ₘ objectWord n r) ≫
          (tensorPowIso X h).hom) := by
  rw [arcOp_apply, ← mul_apply_eq_comp, zpow_neg, inv_mul_cancel, one_apply_eq_self, ← map_sum]
  congr 1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_whiskerRight_assoc, hT,
    sum_tensor, Preadditive.comp_sum, Preadditive.sum_comp, whiskerRight_comp_tensorHom_assoc]

end Center

end CategoryTheory
