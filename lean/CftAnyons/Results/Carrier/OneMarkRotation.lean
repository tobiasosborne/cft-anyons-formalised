/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcOperator
public import CftAnyons.Defs.MarkWord
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Results.Fusion.BendFullTurn
public import CftAnyons.Results.Fusion.InverseTwistScalar
public import CftAnyons.Results.Fusion.RingRotation
public import CftAnyons.Results.Fusion.SphericalTrace

/-!
# Words with one charged letter on the ring, and the seam

Module `one-mark-rotation`. A ring state `f : a ⟶ b` followed by a word with one charged letter
`c : b ⟶ X` and unit letters in the other cells is moved by the rotation `U` one cell to the right.
From the last cell to the first the charged letter crosses the seam, and there `U` contributes
exactly the inverse of the inverse twist of the puncture `z = (a, e)`.

## Main results

* `CategoryTheory.markWord_append_unit`, `CategoryTheory.markWord_append_mark`: concatenation.
* `CategoryTheory.Center.markWord_comp_dagger`: the words are orthogonal.
* `CategoryTheory.Center.bend_comp_tensorHom_of`: covariance of the bend map in both factors.
* `CategoryTheory.Center.ringRotation_comp_markWord_castSucc`: one step of the rotation.
* `CategoryTheory.Center.inverseTwist_comp_ringRotation_comp_markWord_last`: the seam.
* `CategoryTheory.Center.ringRotation_pow_comp_markWord_zero`: the position of the charged letter.
* `CategoryTheory.Center.arcOp_comp_markWord`, `CategoryTheory.Center.arcOp_comp_markWord_of_unit`:
  operators on an arc with and without the charged letter.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

section Append

private theorem append_comp_cast_succ {ι : Type*} {k n M : ℕ} (h : k + 1 + n = M + 1)
    (h' : k + n = M) (u : Fin (k + 1) → ι) (r : Fin n → ι) :
    Fin.append u r ∘ Fin.cast h.symm =
      Fin.cons (u 0) (Fin.append (Fin.tail u) r ∘ Fin.cast h'.symm) := by
  conv_lhs => rw [← Fin.cons_self_tail u, Fin.append_cons]
  funext i
  cases i using Fin.cases <;> rfl

/-- A word of unit letters followed by a word with one charged letter.
`module: one-mark-rotation.append_unit` -/
theorem markWord_append_unit {C : Type u} [Category.{v} C] [MonoidalCategory C] {b X : C}
    {ι : Type*} (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) {k n M : ℕ} (h : k + n = M) (j : Fin n)
    (u : Fin k → ι) (r : Fin n → ι) :
    (λ_ b).inv ≫ (unitWord v k u ⊗ₘ markWord c v n j r) ≫ (tensorPowIso X h).hom =
      markWord c v M (Fin.cast h (Fin.natAdd k j)) (Fin.append u r ∘ Fin.cast h.symm) := by
  induction k generalizing M with
  | zero =>
    obtain rfl : M = n := by omega
    have e : Fin.append u r ∘ Fin.cast h.symm = r := by
      funext i
      exact (congrArg (Fin.append u r) (Fin.ext (by simp))).trans (Fin.append_right u r i)
    have ej : Fin.cast h (Fin.natAdd 0 j) = j := Fin.ext (by simp)
    rw [e, ej, unitWord_zero, tensorPowIso_zero]
    change (λ_ b).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ markWord c v M j r) ≫ _ = _
    monoidal
  | succ k ih =>
    obtain ⟨M, rfl⟩ : ∃ L, M = L + 1 := ⟨k + n, by omega⟩
    have h' : k + n = M := by omega
    have ej : Fin.cast h (Fin.natAdd (k + 1) j) = (Fin.cast h' (Fin.natAdd k j)).succ :=
      Fin.ext (by simp; omega)
    rw [append_comp_cast_succ h h', ej, unitWord_succ, markWord_succ, Fin.cons_zero, Fin.tail_cons,
      tensorPowIso_succ_hom X h h', ← ih h' (Fin.tail u)]
    monoidal

/-- A word with one charged letter followed by a word of unit letters.
`module: one-mark-rotation.append_mark` -/
theorem markWord_append_mark {C : Type u} [Category.{v} C] [MonoidalCategory C] {b X : C}
    {ι : Type*} (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) {k n M : ℕ} (h : k + n = M) (j : Fin k)
    (u : Fin k → ι) (r : Fin n → ι) :
    (ρ_ b).inv ≫ (markWord c v k j u ⊗ₘ unitWord v n r) ≫ (tensorPowIso X h).hom =
      markWord c v M (Fin.cast h (Fin.castAdd n j)) (Fin.append u r ∘ Fin.cast h.symm) := by
  induction k generalizing M with
  | zero => exact j.elim0
  | succ k ih =>
    obtain ⟨M, rfl⟩ : ∃ L, M = L + 1 := ⟨k + n, by omega⟩
    have h' : k + n = M := by omega
    rw [append_comp_cast_succ h h', tensorPowIso_succ_hom X h h']
    cases j using Fin.cases with
    | zero =>
      have ej : Fin.cast h (Fin.castAdd n (0 : Fin (k + 1))) = 0 := Fin.ext (by simp)
      rw [ej, markWord_zero, markWord_zero, Fin.tail_cons, ← unitWord_append v h' (Fin.tail u)]
      monoidal
    | succ j =>
      have ej : Fin.cast h (Fin.castAdd n j.succ) = (Fin.cast h' (Fin.castAdd n j)).succ :=
        Fin.ext (by simp)
      rw [ej, markWord_succ, markWord_succ, Fin.cons_zero, Fin.tail_cons, ← ih h' j (Fin.tail u)]
      monoidal

/-- A morphism before the charged letter is a morphism before the word.
Auxiliary to `module: one-mark-rotation.seam`. -/
theorem markWord_precomp {C : Type u} [Category.{v} C] [MonoidalCategory C] {a b X : C}
    {ι : Type*} (f : a ⟶ b) (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) {M : ℕ} (j : Fin M)
    (w : Fin M → ι) : markWord (f ≫ c) v M j w = f ≫ markWord c v M j w := by
  have right {Z : C} (u : 𝟙_ C ⟶ Z) :
      (ρ_ a).inv ≫ (f ≫ c ⊗ₘ u) = f ≫ (ρ_ b).inv ≫ (c ⊗ₘ u) := by
    rw [rightUnitor_inv_naturality_assoc, whiskerRight_comp_tensorHom]
  have left {Z : C} (u : 𝟙_ C ⟶ X) (h : b ⟶ Z) :
      (λ_ a).inv ≫ (u ⊗ₘ f ≫ h) = f ≫ (λ_ b).inv ≫ (u ⊗ₘ h) := by
    rw [leftUnitor_inv_naturality_assoc, whiskerLeft_comp_tensorHom]
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    cases j using Fin.cases with
    | zero => exact right _
    | succ j =>
      rw [markWord_succ, markWord_succ, ih]
      exact left _ _

end Append

namespace Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Inner

/-- The words of orthonormal copies of the unit are orthonormal.
Auxiliary to `module: one-mark-rotation.inner`. -/
theorem unitWord_comp_unitWord_dagger {X : C} {ι : Type*} [DecidableEq ι]
    {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v) (M : ℕ) (w w' : Fin M → ι) :
    unitWord v M w ≫ (unitWord v M w')† = if w = w' then 𝟙 _ else 0 := by
  induction M with
  | zero =>
    rw [unitWord_zero, unitWord_zero, ite_eq_left (Subsingleton.elim w w')]
    change (𝟙 (𝟙_ C)) ≫ (𝟙 (𝟙_ C))† = _
    simp
  | succ M ih =>
    rw [unitWord_succ, unitWord_succ]
    change ((λ_ (𝟙_ C)).inv ≫ (v (w 0) ⊗ₘ unitWord v M (Fin.tail w))) ≫
      ((λ_ (𝟙_ C)).inv ≫ (v (w' 0) ⊗ₘ unitWord v M (Fin.tail w')))† = _
    simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_leftUnitor_inv,
      DaggerCategory.dagger_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, ih]
    by_cases h : w 0 = w' 0
    · rw [h, hv.1]
      by_cases ht : Fin.tail w = Fin.tail w'
      · have hw : w = w' := by
          rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', h, ht]
        simp [hw]
      · have hw : w ≠ w' := fun e ↦ ht (congrArg Fin.tail e)
        simp [ht, hw]
    · have hw : w ≠ w' := fun e ↦ h (congrFun e 0)
      simp [hv.2 _ _ h, hw]

/-- Words with one charged letter are orthogonal unless the charged letter is in the same cell and
the unit letters agree. `module: one-mark-rotation.inner` -/
theorem markWord_comp_dagger {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {b b₁ X : C}
    {ι : Type*} [DecidableEq ι] (c : b ⟶ X) (c₁ : b₁ ⟶ X) {v : ι → (𝟙_ C ⟶ X)}
    (hv : IsUnitCopies v) (hc : ∀ i, c ≫ (v i)† = 0) (hc₁ : ∀ i, v i ≫ c₁† = 0) (M : ℕ)
    (j j₁ : Fin M) (w w₁ : Fin M → ι) :
    markWord c v M j w ≫ (markWord c₁ v M j₁ w₁)† =
      if j = j₁ ∧ ∀ i, i ≠ j → w i = w₁ i then c ≫ c₁† else 0 := by
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    cases j using Fin.cases with
    | zero =>
      cases j₁ using Fin.cases with
      | zero =>
        have hw : (∀ i, i ≠ 0 → w i = w₁ i) ↔ Fin.tail w = Fin.tail w₁ := by
          simp [Fin.forall_fin_succ, funext_iff, Fin.tail]
        change ((ρ_ b).inv ≫ (c ⊗ₘ unitWord v M (Fin.tail w))) ≫
          ((ρ_ b₁).inv ≫ (c₁ ⊗ₘ unitWord v M (Fin.tail w₁)))† = _
        simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_rightUnitor_inv,
          DaggerCategory.dagger_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc,
          unitWord_comp_unitWord_dagger hv, hw, true_and]
        split_ifs <;> simp
      | succ j₁ =>
        change ((ρ_ b).inv ≫ (c ⊗ₘ unitWord v M (Fin.tail w))) ≫
          ((λ_ b₁).inv ≫ (v (w₁ 0) ⊗ₘ markWord c₁ v M j₁ (Fin.tail w₁)))† = _
        simp [hc, (Fin.succ_ne_zero j₁).symm]
    | succ j =>
      cases j₁ using Fin.cases with
      | zero =>
        change ((λ_ b).inv ≫ (v (w 0) ⊗ₘ markWord c v M j (Fin.tail w))) ≫
          ((ρ_ b₁).inv ≫ (c₁ ⊗ₘ unitWord v M (Fin.tail w₁)))† = _
        simp [hc₁]
      | succ j₁ =>
        have hw : (∀ i, i ≠ j.succ → w i = w₁ i) ↔
            w 0 = w₁ 0 ∧ ∀ i, i ≠ j → Fin.tail w i = Fin.tail w₁ i := by
          simp [Fin.forall_fin_succ, Fin.tail, (Fin.succ_ne_zero j).symm]
        change ((λ_ b).inv ≫ (v (w 0) ⊗ₘ markWord c v M j (Fin.tail w))) ≫
          ((λ_ b₁).inv ≫ (v (w₁ 0) ⊗ₘ markWord c₁ v M j₁ (Fin.tail w₁)))† = _
        simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_leftUnitor_inv,
          DaggerCategory.dagger_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc,
          ih, hw, Fin.succ_inj]
        by_cases h : w 0 = w₁ 0
        · rw [h, hv.1]
          simp only [true_and]
          split_ifs <;> simp
        · simp [hv.2 _ _ h, h]

/-- A word with one charged letter is orthogonal to the unit words if its charged letter is
orthogonal to the unit letters. Auxiliary to `module: one-mark-rotation.inner`. -/
theorem markWord_comp_dagger_unitWord {b X : C} {ι : Type*} {c : b ⟶ X} {v : ι → (𝟙_ C ⟶ X)}
    (hc : ∀ i, c ≫ (v i)† = 0) {M : ℕ} (j : Fin M) (w w₁ : Fin M → ι) :
    markWord c v M j w ≫ (unitWord v M w₁)† = 0 := by
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    change _ ≫ ((λ_ (𝟙_ C)).inv ≫ (v (w₁ 0) ⊗ₘ unitWord v M (Fin.tail w₁)))† = 0
    cases j using Fin.cases with
    | zero =>
      change ((ρ_ b).inv ≫ (c ⊗ₘ unitWord v M (Fin.tail w))) ≫ _ = 0
      simp [hc]
    | succ j =>
      change ((λ_ b).inv ≫ (v (w 0) ⊗ₘ markWord c v M j (Fin.tail w))) ≫ _ = 0
      simp [ih]

end Inner

section Rotation

-- The interface supplies unitarity, although the calculation only uses naturality.
set_option linter.unusedVariables false in
/-- The bend map is covariant under morphisms of both factors: `L_X ((S ⊗ T) f) = (T ⊗ S) L_A f`.
`module: one-mark-rotation.covariance` -/
theorem bend_comp_tensorHom_of {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (z : Center C)
    (hz : z.2.IsUnitary) (A A' X X' V W : C) [ExactPairing A A'] [IsStandard A A']
    [ExactPairing X X'] [IsStandard X X'] (f : z.1 ⟶ A ⊗ V) (S : A ⟶ X) (T : V ⟶ W) :
    bend ℂ z X X' W (f ≫ (S ⊗ₘ T)) = bend ℂ z A A' V f ≫ (T ⊗ₘ S) := by
  have hS : bendLeft X' (f ≫ S ▷ V) = transpose A' X' S ▷ z.1 ≫ bendLeft A' f := by
    calc
      _ = X' ◁ f ⊗≫ (X' ◁ S ≫ ε_ X X') ▷ V ⊗≫ 𝟙 V := by rw [bendLeft]; monoidal
      _ = (X' ◁ f ≫ transpose A' X' S ▷ (A ⊗ V)) ⊗≫ ε_ A A' ▷ V ⊗≫ 𝟙 V := by
        rw [← transpose_comp_evaluation A' X']; monoidal
      _ = _ := by rw [whisker_exchange, bendLeft]; monoidal
  have key : bend ℂ z X X' V (f ≫ S ▷ V) = bend ℂ z A A' V f ≫ V ◁ S := by
    calc
      _ = 𝟙 z.1 ⊗≫ z.1 ◁ ((ε_ X X')† ≫ transpose A' X' S ▷ X) ⊗≫
            ((z.2.β A').hom ≫ bendLeft A' f) ▷ X := by
        change 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ X X')† ⊗≫ ((z.2.β X').hom ≫ bendLeft X' (f ≫ S ▷ V)) ▷ X = _
        rw [hS, ← HalfBraiding.naturality_assoc]; monoidal
      _ = 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ A A')† ⊗≫
            ((z.1 ⊗ A') ◁ S ≫ ((z.2.β A').hom ≫ bendLeft A' f) ▷ X) := by
        rw [dagger_evaluation_comp_transpose]; monoidal
      _ = (𝟙 z.1 ⊗≫ z.1 ◁ (ε_ A A')† ⊗≫ ((z.2.β A').hom ≫ bendLeft A' f) ▷ A) ≫ V ◁ S := by
        rw [whisker_exchange]; monoidal
  rw [tensorHom_def, ← Category.assoc, bend_comp_whiskerLeft, key, tensorHom_def', Category.assoc]

/-- Bending an inserted unit moves it to the other side. -/
private theorem bend_unit_leftUnitor_inv (z : Center C) {b : C} (f : z.1 ⟶ b) :
    bend ℂ z (𝟙_ C) (𝟙_ C) b (f ≫ (λ_ b).inv) = f ≫ (ρ_ b).inv := by
  have cap : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [bend_apply, cap, DaggerCategory.dagger_rightUnitor_hom, HalfBraiding.β_tensorUnit_hom]
  monoidal

private theorem append_tail_eq_comp_finRotate {ι : Type*} {M : ℕ} (w : Fin (M + 1) → ι) :
    Fin.append (Fin.tail w) (fun _ : Fin 1 ↦ w 0) = w ∘ finRotate (M + 1) := by
  rw [Fin.append_right_eq_snoc, Fin.snoc_eq_cons_rotate, Fin.cons_self_tail]
  rfl

private theorem comp_finRotate_symm_comp {ι : Type*} {M : ℕ} (w : Fin M → ι) :
    (w ∘ (finRotate M).symm) ∘ finRotate M = w := by
  funext i
  exact congrArg w ((finRotate M).symm_apply_apply i)

set_option backward.isDefEq.respectTransparency false in
private theorem ringRotation_symm_comp_markWord_succ (z : Center C) (hz : z.2.IsUnitary) (X X' : C)
    [ExactPairing X X'] [IsStandard X X'] {b : C} {ι : Type*} (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X))
    {M : ℕ} (f : z.1 ⟶ b) (j : Fin M) (w : Fin (M + 1) → ι) :
    (ringRotation z X X' (M + 1)).symm (f ≫ markWord c v (M + 1) j.succ w) =
      f ≫ markWord c v (M + 1) j.castSucc (w ∘ finRotate (M + 1)) := by
  rw [ringRotation_succ_symm_apply, markWord_succ, ← Category.assoc,
    bend_comp_tensorHom_of z hz (𝟙_ C) (𝟙_ C) X X', bend_unit_leftUnitor_inv,
    ← append_tail_eq_comp_finRotate]
  have happ := markWord_append_mark c v (rfl : M + 1 = M + 1) j (Fin.tail w) (fun _ ↦ w 0)
  change _ = markWord c v (M + 1) j.castSucc
    (Fin.append (Fin.tail w) (fun _ : Fin 1 ↦ w 0)) at happ
  rw [← happ, unitWord_one]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    tensorHom_comp_whiskerLeft_assoc]

/-- The rotation moves the charged letter and all unit letters by one cell, without a phase, as
long as the charged letter does not cross the seam. `module: one-mark-rotation.step` -/
theorem ringRotation_comp_markWord_castSucc {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (X X' : C) [ExactPairing X X'] [IsStandard X X'] {b : C}
    {ι : Type*} (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) {M : ℕ} (f : z.1 ⟶ b) (j : Fin M)
    (w : Fin (M + 1) → ι) :
    ringRotation z X X' (M + 1) (f ≫ markWord c v (M + 1) j.castSucc w) =
      f ≫ markWord c v (M + 1) j.succ (w ∘ (finRotate (M + 1)).symm) := by
  rw [← LinearEquiv.eq_symm_apply, ringRotation_symm_comp_markWord_succ z hz,
    comp_finRotate_symm_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem ringRotation_symm_comp_markWord_zero (z : Center C) (hz : z.2.IsUnitary) (a' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] (X X' : C) [ExactPairing X X'] [IsStandard X X']
    (b b' : C) [ExactPairing b b'] [IsStandard b b'] {ι : Type*} (c : b ⟶ X)
    (v : ι → (𝟙_ C ⟶ X)) (M : ℕ) (f : z.1 ⟶ b) (w : Fin (M + 1) → ι) :
    (ringRotation z X X' (M + 1)).symm (f ≫ markWord c v (M + 1) 0 w) =
      inverseTwist z a' ≫ f ≫ markWord c v (M + 1) (Fin.last M) (w ∘ finRotate (M + 1)) := by
  have hb := bend_tensorUnit z hz a' b b' f
  rw [← Iso.eq_comp_inv] at hb
  rw [ringRotation_succ_symm_apply, markWord_zero, ← Category.assoc,
    bend_comp_tensorHom_of z hz b b' X X', hb, ← append_tail_eq_comp_finRotate]
  have happ := markWord_append_unit c v (rfl : M + 1 = M + 1) 0 (Fin.tail w) (fun _ ↦ w 0)
  change _ = markWord c v (M + 1) (Fin.last M)
    (Fin.append (Fin.tail w) (fun _ : Fin 1 ↦ w 0)) at happ
  rw [← happ, markWord_one]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    tensorHom_comp_whiskerLeft_assoc]

/-- The charged letter crosses the seam with the twist of the puncture and no other factor:
`U (m_{c,M,w} f) τ_z = m_{c,0,w σ⁻¹} f` with the inverse twist `τ_z`.
`module: one-mark-rotation.seam` -/
theorem inverseTwist_comp_ringRotation_comp_markWord_last {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
    [IsUnitaryFusionCategory C] (z : Center C) (hz : z.2.IsUnitary) (a' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] (X X' : C) [ExactPairing X X'] [IsStandard X X']
    (b b' : C) [ExactPairing b b'] [IsStandard b b'] {ι : Type*} (c : b ⟶ X)
    (v : ι → (𝟙_ C ⟶ X)) (M : ℕ) (f : z.1 ⟶ b) (w : Fin (M + 1) → ι) :
    inverseTwist z a' ≫
        ringRotation z X X' (M + 1) (f ≫ markWord c v (M + 1) (Fin.last M) w) =
      f ≫ markWord c v (M + 1) 0 (w ∘ (finRotate (M + 1)).symm) := by
  obtain ⟨t, ht⟩ := exists_hom_f_eq_inverseTwist z hz a'
  rw [← ht, ← ringRotation_centre_comp z hz, ← LinearEquiv.eq_symm_apply, ht,
    ringRotation_symm_comp_markWord_zero z hz a' X X' b b', comp_finRotate_symm_comp]

/-- The word with the charged letter in the cell `j` is the `j`-th rotation of a word with the
charged letter in the first cell. `module: one-mark-rotation.position` -/
theorem ringRotation_pow_comp_markWord_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (X X' : C) [ExactPairing X X'] [IsStandard X X'] {b : C}
    {ι : Type*} (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) {M : ℕ} (f : z.1 ⟶ b) (j : Fin (M + 1))
    (w : Fin (M + 1) → ι) :
    (ringRotation z X X' (M + 1) ^ (j : ℕ)) (f ≫ markWord c v (M + 1) 0 w) =
      f ≫ markWord c v (M + 1) j (w ∘ ⇑((finRotate (M + 1))⁻¹ ^ (j : ℕ))) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ', mul_apply_eq_comp, ih,
      ringRotation_comp_markWord_castSucc z hz, pow_succ]
    rfl

end Rotation

section Arc

private theorem arcOp_zpow_ringRotation (z : Center C) (X X' : C) [ExactPairing X X'] {k n M : ℕ}
    (h : k + n = M) (T : tensorPow X k ⟶ tensorPow X k) (l : ℤ) (g : z.1 ⟶ tensorPow X M) :
    arcOp z X X' h l T ((ringRotation z X X' M ^ l) g) = (ringRotation z X X' M ^ l)
      (g ≫ (tensorPowIso X h).inv ≫ T ▷ tensorPow X n ≫ (tensorPowIso X h).hom) := by
  rw [arcOp_apply, ← mul_apply_eq_comp, zpow_neg, inv_mul_cancel, one_apply_eq_self]

/-- An operator on an arc that contains the charged letter acts by its matrix on the words of the
arc. `module: one-mark-rotation.arc_mark` -/
theorem arcOp_comp_markWord {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (z : Center C)
    (X X' : C) [ExactPairing X X'] {b : C} {ι : Type*} [Fintype ι] (c : b ⟶ X)
    (v : ι → (𝟙_ C ⟶ X)) {k n M : ℕ} (h : k + n = M) (T : tensorPow X k ⟶ tensorPow X k)
    (t : (Fin k × (Fin k → ι)) → (Fin k × (Fin k → ι)) → ℂ)
    (hT : ∀ j u, markWord c v k j u ≫ T = ∑ p, t (j, u) p • markWord c v k p.1 p.2) (l : ℤ)
    (f : z.1 ⟶ b) (j : Fin k) (u : Fin k → ι) (r : Fin n → ι) :
    arcOp z X X' h l T ((ringRotation z X X' M ^ l) (f ≫ markWord c v M
        (Fin.cast h (Fin.castAdd n j)) (Fin.append u r ∘ Fin.cast h.symm))) =
      ∑ p, t (j, u) p • (ringRotation z X X' M ^ l) (f ≫ markWord c v M
        (Fin.cast h (Fin.castAdd n p.1)) (Fin.append p.2 r ∘ Fin.cast h.symm)) := by
  rw [arcOp_zpow_ringRotation]
  simp only [← _root_.map_smul, ← map_sum]
  congr 1
  simp only [← markWord_append_mark c v h, Category.assoc, Iso.hom_inv_id_assoc,
    tensorHom_comp_whiskerRight_assoc, hT, sum_tensor, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- An operator on an arc without the charged letter acts by its matrix on the unit words of the
arc. `module: one-mark-rotation.arc_unit` -/
theorem arcOp_comp_markWord_of_unit {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (z : Center C)
    (X X' : C) [ExactPairing X X'] {b : C} {ι : Type*} [Fintype ι] (c : b ⟶ X)
    (v : ι → (𝟙_ C ⟶ X)) {k n M : ℕ} (h : k + n = M) (T : tensorPow X k ⟶ tensorPow X k)
    (t : (Fin k → ι) → (Fin k → ι) → ℂ)
    (hT : ∀ u, unitWord v k u ≫ T = ∑ u', t u u' • unitWord v k u') (l : ℤ)
    (f : z.1 ⟶ b) (j : Fin n) (u : Fin k → ι) (r : Fin n → ι) :
    arcOp z X X' h l T ((ringRotation z X X' M ^ l) (f ≫ markWord c v M
        (Fin.cast h (Fin.natAdd k j)) (Fin.append u r ∘ Fin.cast h.symm))) =
      ∑ u', t u u' • (ringRotation z X X' M ^ l) (f ≫ markWord c v M
        (Fin.cast h (Fin.natAdd k j)) (Fin.append u' r ∘ Fin.cast h.symm)) := by
  rw [arcOp_zpow_ringRotation]
  simp only [← _root_.map_smul, ← map_sum]
  congr 1
  simp only [← markWord_append_unit c v h, Category.assoc, Iso.hom_inv_id_assoc,
    tensorHom_comp_whiskerRight_assoc, hT, sum_tensor, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

end Arc

end Center

end CategoryTheory
