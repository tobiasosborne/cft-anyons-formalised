/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SectorClockForm.Letters
public import CftAnyons.Results.Carrier.SectorClockForm.Reading
public import CftAnyons.Results.Carrier.SectorClockForm.Sectors
public import CftAnyons.Results.Fusion.ObjectWordWindow
import CftAnyons.ForMathlib.FinRotatePow

/-!
# Gates with charged letters on the states of a clock word

Part of module `sector-clock-form`, steps ⟨1⟩2 to ⟨1⟩9 and ⟨1⟩11. The sector of a clock word is
spanned by the states with letters in a window of one or two cells and letters outside of it, for
every position of the window. A gate acts on the letters in the window only. So it moves the sectors
as it moves the clock letters.

## Main results

* `CategoryTheory.Center.range_wordSectorMap_eq_iInf`: the word sectors are the states on which no
  cell is unused.
* `CategoryTheory.Center.readPair_letterPair_eq_zero`,
  `CategoryTheory.Center.inner_readPair_eq_zero`: reading two cells.
* `CategoryTheory.Center.arcOp_letterPair_mem`, `CategoryTheory.Center.arcOp_letterPair_eq_zero`,
  `CategoryTheory.Center.arcOp_sum_letterPair`: gates on two cells.
* `CategoryTheory.Center.arcOp_letter_mem`, `CategoryTheory.Center.arcOp_letterProjection`: gates on
  one cell.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory ExactPairing ContinuousLinearMap CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

namespace Center

section Vector

variable (z : Center C) (X X' : C) [ExactPairing X X'] {k m M : ℕ} (h : k + m = M) (j : ℤ)
  {B B' : C}

/-- The state of the ring with the morphism `p` on the `k` cells from the cell `j` on and the
morphism `o` on the other cells. -/
private def windowVec (p : B ⟶ tensorPow X k) (o : B' ⟶ tensorPow X m) (f : z.1 ⟶ B ⊗ B') :
    z.1 ⟶ tensorPow X M :=
  (ringRotation z X X' M ^ j) (f ≫ (p ⊗ₘ o) ≫ (tensorPowIso X h).hom)

/-- An arc operator acts on the morphism in its cells. -/
private theorem arcOp_windowVec (T : tensorPow X k ⟶ tensorPow X k) (p : B ⟶ tensorPow X k)
    (o : B' ⟶ tensorPow X m) (f : z.1 ⟶ B ⊗ B') :
    arcOp z X X' h j T (windowVec z X X' h j p o f) = windowVec z X X' h j (p ≫ T) o f := by
  rw [arcOp_apply, windowVec, ringRotation_zpow_neg_apply, windowVec]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_whiskerRight_assoc]

/-- A morphism before the one in the window moves to the coefficient. -/
private theorem windowVec_comp {D : C} (c : B ⟶ D) (p : D ⟶ tensorPow X k)
    (o : B' ⟶ tensorPow X m) (f : z.1 ⟶ B ⊗ B') :
    windowVec z X X' h j (c ≫ p) o f = windowVec z X X' h j p o (f ≫ c ▷ B') := by
  simp only [windowVec, Category.assoc, whiskerRight_comp_tensorHom_assoc]

private theorem windowVec_zero (o : B' ⟶ tensorPow X m) (f : z.1 ⟶ B ⊗ B') :
    windowVec z X X' h j 0 o f = 0 := by
  simp [windowVec]

private theorem windowVec_smul (c : ℂ) (p : B ⟶ tensorPow X k) (o : B' ⟶ tensorPow X m)
    (f : z.1 ⟶ B ⊗ B') :
    windowVec z X X' h j (c • p) o f = c • windowVec z X X' h j p o f := by
  simp [windowVec, tensorHom_def]

variable {L : Type*} {A : L → C} {X}

/-- Every state of a word is a state with the letters of the word in the window and outside. -/
private theorem exists_windowVec_eq [IsStandard X X'] [NeZero M] (hz : z.2.IsUnitary)
    (x : ∀ l, A l ⟶ X) (u : Fin M → L)
    (p : Fin k → L) (o : Fin m → L)
    (hp : ∀ i, p i = u ((finRotate M ^ j) (Fin.cast h (Fin.castAdd m i))))
    (ho : ∀ i, o i = u ((finRotate M ^ j) (Fin.cast h (Fin.natAdd k i)))) :
    ∃ Ψ : (z.1 ⟶ wordObj M fun i ↦ A (u i)) ≃ₗ[ℂ]
        (z.1 ⟶ wordObj k (fun i ↦ A (p i)) ⊗ wordObj m fun i ↦ A (o i)),
      ∀ f, f ≫ objectWord M (fun i ↦ x (u i)) = windowVec z X X' h j
        (objectWord k fun i ↦ x (p i)) (objectWord m fun i ↦ x (o i)) (Ψ f) := by
  obtain rfl := funext hp
  obtain rfl := funext ho
  obtain ⟨Ψ, -, hΨ⟩ := exists_objectWord_window z hz h j fun i ↦ A (u i)
  exact ⟨Ψ, hΨ X X' fun i ↦ x (u i)⟩

end Vector

section Sites

variable {k m M : ℕ} (h : k + m = M) (j : ℤ)

/-- Every cell is in the window or outside. -/
private theorem forall_site_iff {P : Fin M → Prop} : (∀ i, P i) ↔
    (∀ i, P ((finRotate M ^ j) (Fin.cast h (Fin.castAdd m i)))) ∧
      ∀ i, P ((finRotate M ^ j) (Fin.cast h (Fin.natAdd k i))) := by
  subst h
  rw [(finRotate (k + m) ^ j).surjective.forall, Fin.forall_fin_add]
  rfl

/-- No cell is both in the window and outside. -/
private theorem site_ne (i : Fin k) (i' : Fin m) :
    (finRotate M ^ j) (Fin.cast h (Fin.castAdd m i)) ≠
      (finRotate M ^ j) (Fin.cast h (Fin.natAdd k i')) := by
  refine fun e ↦ absurd (congrArg Fin.val ((finRotate M ^ j).injective e)) ?_
  simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  omega

/-- A word is given by its letters in the window and outside. -/
private theorem exists_word_eq {L : Type*} (p : Fin k → L) (o : Fin m → L) : ∃ u : Fin M → L,
    (∀ i, p i = u ((finRotate M ^ j) (Fin.cast h (Fin.castAdd m i)))) ∧
      ∀ i, o i = u ((finRotate M ^ j) (Fin.cast h (Fin.natAdd k i))) := by
  subst h
  exact ⟨Fin.append p o ∘ ⇑(finRotate (k + m) ^ j)⁻¹, by simp, by simp⟩

private theorem site_zero {N : ℕ} (h : k + 1 + m = N) (j : Fin N) :
    (finRotate N ^ ((j : ℕ) : ℤ)) (Fin.cast h (Fin.castAdd m 0)) = j := by
  apply Fin.ext
  rw [zpow_natCast, val_finRotate_pow]
  simp [Nat.mod_eq_of_lt j.isLt]

private theorem site_one {N : ℕ} (h : 2 + m = N) (j : Fin N) :
    (finRotate N ^ ((j : ℕ) : ℤ)) (Fin.cast h (Fin.castAdd m 1)) = finRotate N j := by
  apply Fin.ext
  rw [zpow_natCast, val_finRotate_pow, val_finRotate]
  simp [add_comm]

end Sites

variable {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
  (z : Center C) (a' X X' : C) [ExactPairing z.1 a'] [ExactPairing X X']

section Sector

variable {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}
  {w w' : Fin (n * R) → ClockLetter Q (n * R)}
  (hz : z.2.IsUnitary) [IsStandard X X'] [NeZero (n * R)] {k m : ℕ} (h : k + m = n * R) (j : ℤ)
include hz

omit [Fintype Q] [Fintype V] in
/-- A state with letters in the window and outside is in the sector of their clock letters. -/
private theorem windowVec_mem_wordSector {p : Fin k → SectorLetter Q n R V}
    {o : Fin m → SectorLetter Q n R V}
    (hp : ∀ i, (p i).1 = w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.castAdd m i))))
    (ho : ∀ i, (o i).1 = w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.natAdd k i)))) (f) :
    windowVec z X X' h j (objectWord k fun i ↦ v (p i)) (objectWord m fun i ↦ v (o i)) f ∈
      wordSector z a' X v w := by
  obtain ⟨u, hu, hu'⟩ := exists_word_eq h j p o
  obtain rfl : w = fun i ↦ (u i).1 := funext <| (forall_site_iff h j).2
    ⟨fun i ↦ by rw [← hu, hp], fun i ↦ by rw [← hu', ho]⟩
  obtain ⟨Ψ, hΨ⟩ := exists_windowVec_eq (A := fun l ↦ T.obj l.1) z X' h j hz v u p o hu hu'
  refine Submodule.subset_span ⟨fun i ↦ (u i).2, Ψ.symm f, ?_⟩
  exact ((hΨ _).trans (by rw [Ψ.apply_symm_apply])).symm

omit [Fintype Q] [Fintype V] in
/-- The sector of a clock word is spanned by the states with letters in the window and outside. -/
private theorem wordSector_le {S : Submodule ℂ (RingSpace z a' X (n * R))}
    (hS : ∀ (p : Fin k → SectorLetter Q n R V) (o : Fin m → SectorLetter Q n R V) (f),
      (∀ i, (p i).1 = w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.castAdd m i)))) →
      (∀ i, (o i).1 = w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.natAdd k i)))) →
      windowVec z X X' h j (objectWord k fun i ↦ v (p i)) (objectWord m fun i ↦ v (o i)) f ∈ S) :
    wordSector z a' X v w ≤ S := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, f, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := exists_windowVec_eq (A := fun l : SectorLetter Q n R V ↦ T.obj l.1) z X' h j hz
    v (fun i ↦ ⟨w i, x i⟩) _ _ (fun _ ↦ rfl) fun _ ↦ rfl
  exact (hΨ f) ▸ hS _ _ (Ψ f) (fun _ ↦ rfl) fun _ ↦ rfl

omit [Fintype Q] [Fintype V] in
/-- A gate that maps every group of letters with the clock letters of the word to a multiple. -/
private theorem ringOp_arcOp_eq_smul (g : tensorPow X k ⟶ tensorPow X k) (c : ℂ)
    (hg : ∀ p : Fin k → SectorLetter Q n R V,
      (∀ i, (p i).1 = w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.castAdd m i)))) →
        (objectWord k fun i ↦ v (p i)) ≫ g = c • objectWord k fun i ↦ v (p i))
    {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' h j g) ψ = c • ψ := by
  refine wordSector_le z a' X X' hz h j (S := LinearMap.eqLocus
    (ringOp a' (arcOp z X X' h j g)).toLinearMap (c • LinearMap.id)) (fun p o f hp _ ↦ ?_) hψ
  refine (arcOp_windowVec z X X' h j g _ _ f).trans ?_
  rw [hg p hp]
  exact windowVec_smul z X X' h j c _ _ f

omit [Fintype Q] [Fintype V] in
/-- A gate that maps the letters of `w` in the window to letters of `w'`. -/
private theorem ringOp_arcOp_mem (g : tensorPow X k ⟶ tensorPow X k)
    (hg : ∀ p : Fin k → SectorLetter Q n R V,
      (∀ i, (p i).1 = w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.castAdd m i)))) →
        (objectWord k fun i ↦ v (p i)) ≫ g = 0 ∨ ∃ (p' : Fin k → SectorLetter Q n R V) (t : _),
          (∀ i, (p' i).1 = w' ((finRotate (n * R) ^ j) (Fin.cast h (Fin.castAdd m i)))) ∧
          (objectWord k fun i ↦ v (p i)) ≫ g = t ≫ objectWord k fun i ↦ v (p' i))
    (hw : ∀ i, w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.natAdd k i))) =
      w' ((finRotate (n * R) ^ j) (Fin.cast h (Fin.natAdd k i))))
    {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' h j g) ψ ∈ wordSector z a' X v w' := by
  refine wordSector_le z a' X X' hz h j (S := (wordSector z a' X v w').comap
    (ringOp a' (arcOp z X X' h j g)).toLinearMap) (fun p o f hp ho ↦ ?_) hψ
  have e : ringOp a' (arcOp z X X' h j g) (windowVec z X X' h j (objectWord k fun i ↦ v (p i))
      (objectWord m fun i ↦ v (o i)) f) = windowVec z X X' h j ((objectWord k fun i ↦ v (p i)) ≫ g)
      (objectWord m fun i ↦ v (o i)) f := arcOp_windowVec z X X' h j g _ _ f
  change ringOp a' (arcOp z X X' h j g) _ ∈ wordSector z a' X v w'
  rw [e]
  obtain hp' | ⟨p', t, hp', ht⟩ := hg p hp
  · rw [hp', windowVec_zero]
    exact (wordSector z a' X v w').zero_mem
  · rw [ht, windowVec_comp]
    exact windowVec_mem_wordSector z a' X X' hz h j hp' (fun i ↦ (ho i).trans (hw i)) _

end Sector

section readPair

/-- Reading a state with the morphism `p` in the window. -/
private theorem readPair_windowVec (h : 2 ≤ n * R) (j : ℤ) {B B' Z : C} (g : tensorPow X 2 ⟶ Z)
    (p : B ⟶ tensorPow X 2) (o : B' ⟶ tensorPow X (n * R - 2)) (f : z.1 ⟶ B ⊗ B') :
    readPair z a' X X' h j g (windowVec z X X' (show 2 + (n * R - 2) = n * R by omega) j p o f) =
      f ≫ ((p ≫ g) ⊗ₘ o) := by
  refine (congrArg (· ≫ _) (ringRotation_zpow_neg_apply z X X' j _)).trans ?_
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_whiskerRight]

end readPair

variable {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}
  {w w' : Fin (n * R) → ClockLetter Q (n * R)}

section OneLetter

variable {L : Type*} {A : L → C} {X}

/-- The word of one letter. -/
private def oneLetter {D : C} (x : D ⟶ X) : D ⊗ 𝟙_ C ⟶ tensorPow X 1 := x ▷ 𝟙_ C

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- A word of one letter. -/
private theorem exists_objectWord_one (x : ∀ l, A l ⟶ X) (p : Fin 1 → L) :
    ∃ c : wordObj 1 (fun i ↦ A (p i)) ⟶ A (p 0) ⊗ 𝟙_ C,
      (objectWord 1 fun i ↦ x (p i)) = c ≫ oneLetter (x (p 0)) :=
  ⟨𝟙 (A (p 0) ⊗ 𝟙_ C), (tensorHom_id _ _).trans (Category.id_comp _).symm⟩

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- A letter is a word. -/
private theorem exists_oneLetter (x : ∀ l, A l ⟶ X) (a : L) :
    ∃ c : A a ⊗ 𝟙_ C ⟶ wordObj 1 (fun _ ↦ A a), oneLetter (x a) = c ≫ objectWord 1 fun _ ↦ x a :=
  ⟨𝟙 (A a ⊗ 𝟙_ C), (tensorHom_id _ _).symm.trans (Category.id_comp _).symm⟩

private theorem oneLetter_gate {D E : C} (x : D ⟶ X) (y : E ⟶ X) (t : D ⟶ E) :
    (x† ≫ t ≫ y) ▷ 𝟙_ C = (oneLetter x)† ≫ t ▷ 𝟙_ C ≫ oneLetter y := by
  change _ = (x ▷ 𝟙_ C)† ≫ t ▷ 𝟙_ C ≫ y ▷ 𝟙_ C
  simp

end OneLetter

/-- The letters of a clock word in a window of two cells. -/
private theorem window_two {N : ℕ} {P : Type*} {w : Fin N → P} (h : 2 ≤ N) (j : Fin N)
    {p : Fin 2 → P} (hp : ∀ i, p i = w ((finRotate N ^ ((j : ℕ) : ℤ))
      (Fin.cast (show 2 + (N - 2) = N by omega) (Fin.castAdd (N - 2) i)))) :
    p 0 = w j ∧ p 1 = w (finRotate N j) := by
  refine ⟨(hp 0).trans (congrArg w (site_zero _ j)), (hp 1).trans (congrArg w (site_one _ j))⟩

section Unused

variable {X}

/-- The projection onto the letters with a property is diagonal on the words of one letter. -/
private theorem objectWord_one_comp_letterProjection (hv : IsObjectCopies v)
    (s : SectorLetter Q n R V → Prop) [DecidablePred s] (p : Fin 1 → SectorLetter Q n R V) :
    (objectWord 1 fun i ↦ v (p i)) ≫ letterProjection v s =
      (if s (p 0) then (1 : ℂ) else 0) • objectWord 1 fun i ↦ v (p i) := by
  obtain ⟨c, hc⟩ := exists_objectWord_one (A := fun l : SectorLetter Q n R V ↦ T.obj l.1) v p
  have key := hv.whiskerRight_unit.comp_sum_ite s (p 0)
  have e : letterProjection v s = ∑ a, if s a then (oneLetter (v a))† ≫ oneLetter (v a) else 0 := by
    change (∑ a, if s a then (v a)† ≫ v a else 0) ▷ 𝟙_ C =
      ∑ a, if s a then (v a ▷ 𝟙_ C)† ≫ v a ▷ 𝟙_ C else 0
    rw [sum_whiskerRight]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  rw [hc, e, Category.assoc]
  refine (congrArg (c ≫ ·) key).trans ?_
  split_ifs
  · rw [one_smul]
    rfl
  · rw [zero_smul]
    exact Limits.comp_zero

variable (v)

/-- The letters and the rest of the cell, as one more letter. -/
private def withRest : ∀ l : Option (SectorLetter Q n R V), (l.elim X fun a ↦ T.obj a.1) ⟶ X
  | none => 𝟙 X - ∑ a, (v a)† ≫ v a
  | some a => v a

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- The projection onto the letters keeps the letters and gives zero on the rest. -/
private theorem withRest_comp (hv : IsObjectCopies v) (l : Option (SectorLetter Q n R V)) :
    withRest v l ≫ ∑ a, (v a)† ≫ v a = if l.isSome then withRest v l else 0 := by
  have key (a : SectorLetter Q n R V) : v a ≫ ∑ a, (v a)† ≫ v a = v a := by
    simpa using hv.comp_sum_ite (fun _ ↦ True) a
  cases l with
  | some a => exact key a
  | none =>
    change (𝟙 X - ∑ a, (v a)† ≫ v a) ≫ ∑ a, (v a)† ≫ v a = 0
    simp only [Preadditive.sub_comp, Preadditive.sum_comp, Category.assoc, key, Category.id_comp,
      sub_self]

/-- The letters with the rest are complete. -/
private theorem sum_withRest (hv : IsObjectCopies v) :
    ∑ l, (withRest v l)† ≫ withRest v l = 𝟙 X := by
  have key := withRest_comp v hv none
  rw [Fintype.sum_option]
  change (𝟙 X - ∑ a, (v a)† ≫ v a)† ≫ (𝟙 X - ∑ a, (v a)† ≫ v a) + ∑ a, (v a)† ≫ v a = 𝟙 X
  change (𝟙 X - ∑ a, (v a)† ≫ v a) ≫ ∑ a, (v a)† ≫ v a = 0 at key
  have e : (𝟙 X - ∑ a, (v a)† ≫ v a)† = 𝟙 X - ∑ a, (v a)† ≫ v a := by simp
  rw [e, Preadditive.comp_sub, key, Category.comp_id, sub_zero, sub_add_cancel]

/-- The projection onto the letters on the words of one cell with the rest as a letter. -/
private theorem objectWord_one_withRest_comp (hv : IsObjectCopies v)
    (p : Fin 1 → Option (SectorLetter Q n R V)) :
    (objectWord 1 fun i ↦ withRest v (p i)) ≫ letterProjection v (fun _ ↦ True) =
      if (p 0).isSome then objectWord 1 fun i ↦ withRest v (p i) else 0 := by
  obtain ⟨c, hc⟩ := exists_objectWord_one (withRest v) p
  have e : letterProjection v (fun _ ↦ True) = (∑ a, (v a)† ≫ v a) ▷ 𝟙_ C :=
    congrArg (· ▷ 𝟙_ C) (Finset.sum_congr rfl fun _ _ ↦ ite_eq_left trivial)
  have key : oneLetter (withRest v (p 0)) ≫ letterProjection v (fun _ ↦ True) =
      if (p 0).isSome then oneLetter (withRest v (p 0)) else 0 := by
    rw [e]
    refine (comp_whiskerRight _ _ _).symm.trans ?_
    rw [withRest_comp v hv]
    split_ifs
    · rfl
    · exact MonoidalPreadditive.zero_whiskerRight
  rw [hc, Category.assoc, key]
  split_ifs <;> simp

end Unused

section standard

variable (hz : z.2.IsUnitary) [IsStandard X X'] (hv : IsObjectCopies v)
  (h : 2 ≤ n * R) (j : Fin (n * R))
include hz hv

omit [Fintype Q] [Fintype V] in
/-- Reading a pair of letters that the clock word does not have at the two cells gives zero.
`module: sector-clock-form.form` -/
theorem readPair_letterPair_eq_zero {a b : SectorLetter Q n R V}
    (hw : (w j, w (finRotate _ j)) ≠ (a.1, b.1))
    {Z : C} (g : T.obj a.1 ⊗ T.obj b.1 ⟶ Z) {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    readPair z a' X X' h (j : ℕ) ((letterPair (v a) (v b))† ≫ g) ψ = 0 := by
  have : NeZero (n * R) := ⟨by omega⟩
  refine wordSector_le z a' X X' hz (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
    (S := LinearMap.ker (readPair z a' X X' h (j : ℕ) _).toLinearMap) (fun p o f hp _ ↦ ?_) hψ
  refine (readPair_windowVec z a' X X' h _ _ _ _ f).trans ?_
  obtain ⟨h₀, h₁⟩ := window_two h j hp
  have hp' : (p 0, p 1) ≠ (a, b) := by
    rintro ⟨⟩
    exact hw (Prod.ext h₀.symm h₁.symm)
  rw [← Category.assoc, hv.objectWord_two_comp_dagger p hp', Limits.zero_comp,
    MonoidalPreadditive.zero_tensor, Limits.comp_zero]
  rfl

omit [Fintype Q] [Fintype V] in
/-- Two states whose clock words differ outside the two cells stay orthogonal when these are
read. `module: sector-clock-form.form` -/
theorem inner_readPair_eq_zero {i : Fin (n * R)} (hj : i ≠ j) (hj' : i ≠ finRotate _ j)
    (hw : w i ≠ w' i) {Z : C} (g g' : tensorPow X 2 ⟶ Z) {ψ ψ'}
    (hψ : ψ ∈ wordSector z a' X v w) (hψ' : ψ' ∈ wordSector z a' X v w') :
    ⟪readPair z a' X X' h (j : ℕ) g ψ, readPair z a' X X' h (j : ℕ) g' ψ'⟫_ℂ = 0 := by
  have : NeZero (n * R) := ⟨by omega⟩
  have hN : 2 + (n * R - 2) = n * R := by omega
  obtain ⟨i, rfl⟩ :
      ∃ i', (finRotate (n * R) ^ ((j : ℕ) : ℤ)) (Fin.cast hN (Fin.natAdd 2 i')) = i := by
    by_contra! hi
    refine (forall_site_iff (P := (· ≠ i)) hN ((j : ℕ) : ℤ)).2 ⟨fun i' ↦ ?_, hi⟩ i rfl
    fin_cases i'
    · exact (site_zero hN j).trans_ne hj.symm
    · exact (site_one hN j).trans_ne hj'.symm
  refine wordSector_le z a' X X' hz hN (j : ℕ) (S := LinearMap.ker
    ((innerSL ℂ (readPair z a' X X' h (j : ℕ) g ψ)) ∘L readPair z a' X X' h (j : ℕ) g').toLinearMap)
    (fun p' o' f' _ ho' ↦ ?_) hψ'
  set φ : RingSpace z a' X (n * R) := windowVec z X X' hN (j : ℕ) (objectWord 2 fun i ↦ v (p' i))
    (objectWord (n * R - 2) fun i ↦ v (o' i)) f'
  change ⟪readPair z a' X X' h (j : ℕ) g ψ, readPair z a' X X' h (j : ℕ) g' φ⟫_ℂ = 0
  rw [inner_eq_zero_symm]
  refine wordSector_le z a' X X' hz hN (j : ℕ) (S := LinearMap.ker
    ((innerSL ℂ (readPair z a' X X' h (j : ℕ) g' φ)) ∘L readPair z a' X X' h (j : ℕ) g).toLinearMap)
    (fun p o f _ ho ↦ ?_) hψ
  have key := (hv.objectWord v (n * R - 2)).2 o o' fun e ↦ hw <| by rw [← ho, ← ho', e]
  refine (congrArg₂ (inner ℂ) (readPair_windowVec z a' X X' h _ g' _ _ f')
    (readPair_windowVec z a' X X' h _ g _ _ f)).trans ?_
  change traceForm a' _ _ = 0
  simp only [traceForm, DaggerCategory.dagger_comp, Category.assoc, DaggerCategory.dagger_tensorHom,
    tensorHom_comp_tensorHom_assoc]
  rw [key]
  simp [trace]

omit [Fintype Q] [Fintype V] in
/-- A gate from one pair of letters to another replaces the two clock letters. The hypothesis on the
clock letters is not needed, as the gate gives zero without it.
`module: sector-clock-form.form` -/
theorem arcOp_letterPair_mem {a b c d : SectorLetter Q n R V}
    (_ : (w j, w (finRotate _ j)) = (a.1, b.1))
    (t : T.obj a.1 ⊗ T.obj b.1 ⟶ T.obj c.1 ⊗ T.obj d.1) {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
      ((letterPair (v a) (v b))† ≫ t ≫ letterPair (v c) (v d))) ψ ∈
        wordSector z a' X v (replacePair w j (c.1, d.1)) := by
  have : NeZero (n * R) := ⟨by omega⟩
  have hN : 2 + (n * R - 2) = n * R := by omega
  refine ringOp_arcOp_mem z a' X X' hz hN (j : ℕ) _ (fun p _ ↦ ?_) (fun i ↦ ?_) hψ
  · by_cases hp : (p 0, p 1) = (a, b)
    · obtain ⟨c₂, hc₂⟩ :=
        exists_letterPair_eq_objectWord (A := fun l : SectorLetter Q n R V ↦ T.obj l.1) v c d
      refine .inr ⟨![c, d], (objectWord 2 fun i ↦ v (p i)) ≫ (letterPair (v a) (v b))† ≫ t ≫ c₂,
        Fin.forall_fin_two.2 ⟨?_, ?_⟩, by rw [hc₂]; simp only [Category.assoc]⟩
      · rw [site_zero hN j, replacePair, Function.update_of_ne (finRotate_ne_self h j).symm,
          Function.update_self]
        rfl
      · rw [site_one hN j, replacePair, Function.update_self]
        rfl
    · left
      rw [← Category.assoc, hv.objectWord_two_comp_dagger p hp, Limits.zero_comp]
  · have h₀ := site_ne hN (j : ℕ) 0 i
    have h₁ := site_ne hN (j : ℕ) 1 i
    rw [site_zero hN j] at h₀
    rw [site_one hN j] at h₁
    rw [replacePair, Function.update_of_ne h₁.symm, Function.update_of_ne h₀.symm]

omit [Fintype Q] [Fintype V] in
/-- A gate from a pair of letters that the clock word does not have at the two cells gives zero.
`module: sector-clock-form.form` -/
theorem arcOp_letterPair_eq_zero {a b : SectorLetter Q n R V}
    (hw : (w j, w (finRotate _ j)) ≠ (a.1, b.1))
    (g : T.obj a.1 ⊗ T.obj b.1 ⟶ tensorPow X 2) {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
      ((letterPair (v a) (v b))† ≫ g)) ψ = 0 := by
  have : NeZero (n * R) := ⟨by omega⟩
  refine (ringOp_arcOp_eq_smul z a' X X' hz _ (j : ℕ) _ 0 (fun p hp ↦ ?_) hψ).trans (zero_smul ℂ ψ)
  obtain ⟨h₀, h₁⟩ := window_two h j hp
  have hp' : (p 0, p 1) ≠ (a, b) := by
    rintro ⟨⟩
    exact hw (Prod.ext h₀.symm h₁.symm)
  rw [← Category.assoc, hv.objectWord_two_comp_dagger p hp', Limits.zero_comp, zero_smul]

open Classical in
/-- The projection onto the pairs of letters with a property of their clock letters is diagonal.
`module: sector-clock-form.form` -/
theorem arcOp_sum_letterPair (r : ClockLetter Q (n * R) → ClockLetter Q (n * R) → Prop) {ψ}
    (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
      (∑ a : SectorLetter Q n R V, ∑ b : SectorLetter Q n R V,
        if r a.1 b.1 then (letterPair (v a) (v b))† ≫ letterPair (v a) (v b) else 0)) ψ =
      if r (w j) (w (finRotate _ j)) then ψ else 0 := by
  have : NeZero (n * R) := ⟨by omega⟩
  refine (ringOp_arcOp_eq_smul z a' X X' hz _ (j : ℕ) _
    (if r (w j) (w (finRotate _ j)) then 1 else 0) (fun p hp ↦ ?_) hψ).trans (by
      split_ifs <;> simp)
  obtain ⟨h₀, h₁⟩ := window_two h j hp
  obtain ⟨c, hc⟩ := exists_objectWord_two (A := fun l : SectorLetter Q n R V ↦ T.obj l.1) v p
  have key := hv.letterPair.comp_sum_ite (fun p ↦ r p.1.1 p.2.1) (p 0, p 1)
  rw [Fintype.sum_prod_type] at key
  rw [hc, Category.assoc, key, ← h₀, ← h₁]
  split_ifs <;> simp

omit [Fintype Q] [Fintype V] in
/-- A gate between two letters on one cell with the same clock letter keeps the clock word.
`module: sector-clock-form.form` -/
theorem arcOp_letter_mem {a b : SectorLetter Q n R V} (hab : a.1 = b.1)
    (t : T.obj a.1 ⟶ T.obj b.1) {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) (j : ℕ)
      (((v a)† ≫ t ≫ v b) ▷ 𝟙_ C)) ψ ∈ wordSector z a' X v w := by
  have : NeZero (n * R) := ⟨by omega⟩
  have hN : 1 + (n * R - 1) = n * R := by omega
  rw [oneLetter_gate]
  refine ringOp_arcOp_mem z a' X X' hz hN (j : ℕ) _ (fun p hp ↦ ?_) (fun i ↦ rfl) hψ
  by_cases hp' : p 0 = a
  · obtain ⟨c, hc⟩ := exists_oneLetter (A := fun l : SectorLetter Q n R V ↦ T.obj l.1) v b
    refine .inr ⟨fun _ ↦ b, (objectWord 1 fun i ↦ v (p i)) ≫ (oneLetter (v a))† ≫ t ▷ 𝟙_ C ≫ c,
      fun i ↦ ?_, by rw [hc]; simp only [Category.assoc]⟩
    rw [← hab, ← hp', ← hp i, Subsingleton.elim i 0]
  · obtain ⟨c, hc⟩ := exists_objectWord_one (A := fun l : SectorLetter Q n R V ↦ T.obj l.1) v p
    have key : oneLetter (v (p 0)) ≫ (oneLetter (v a))† = 0 := hv.whiskerRight_unit.2 _ _ hp'
    left
    rw [hc, Category.assoc, ← Category.assoc (oneLetter _), key, Limits.zero_comp, Limits.comp_zero]

open Classical in
/-- The projection onto the letters with a property of their clock letter is diagonal.
`module: sector-clock-form.form` -/
theorem arcOp_letterProjection (s : ClockLetter Q (n * R) → Prop) {ψ}
    (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) (j : ℕ)
      (letterProjection v fun a ↦ s a.1)) ψ = if s (w j) then ψ else 0 := by
  have : NeZero (n * R) := ⟨by omega⟩
  refine (ringOp_arcOp_eq_smul z a' X X' hz _ (j : ℕ) _
    (if s (w j) then 1 else 0) (fun p hp ↦ ?_) hψ).trans (by split_ifs <;> simp)
  have h₀ := (hp 0).trans (congrArg w (site_zero _ j))
  refine (objectWord_one_comp_letterProjection hv _ p).trans ?_
  simp only [h₀]

/-- The unused projections vanish on the word sectors. -/
private theorem unusedSectorAt_eq_zero (l : ℤ) {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega) l ψ = 0 := by
  have : NeZero (n * R) := ⟨by omega⟩
  refine (ringOp_arcOp_eq_smul z a' X X' hz _ l _ 0 (fun p hp ↦ ?_) hψ).trans (zero_smul ℂ ψ)
  have key := objectWord_one_comp_letterProjection hv (fun _ ↦ True) p
  rw [ite_eq_left trivial, one_smul] at key
  rw [Preadditive.comp_sub, zero_smul]
  exact sub_eq_zero.2 ((Category.comp_id _).trans key.symm)

/-- The states on which no cell is unused are those of the word sectors.
`module: sector-clock-form.form` -/
theorem range_wordSectorMap_eq_iInf :
    LinearMap.range (wordSectorMap z a' X v).toLinearMap =
      ⨅ j, LinearMap.ker (unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega) j).toLinearMap := by
  classical
  have : NeZero (n * R) := ⟨by omega⟩
  have hN : 1 + (n * R - 1) = n * R := by omega
  rw [range_wordSectorMap]
  refine le_antisymm (iSup_le fun w ↦ le_iInf fun l ψ hψ ↦
    unusedSectorAt_eq_zero z a' X X' hz hv h l hψ) fun ψ hψ ↦ ?_
  let word (u : Fin (n * R) → Option (SectorLetter Q n R V)) := objectWord (n * R) fun i ↦
    withRest v (u i)
  let ψ₀ : z.1 ⟶ tensorPow X (n * R) := ψ
  -- on every set of cells only the words with letters contribute
  have key (S : Finset (Fin (n * R))) :
      ψ₀ = ∑ u with ∀ j ∈ S, (u j).isSome, (ψ₀ ≫ (word u)†) ≫ word u := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, false_imp_iff, implies_true, Finset.filter_true,
        Category.assoc, ← Preadditive.comp_sum, word]
      rw [sum_dagger_objectWord_comp (sum_withRest v hv), Category.comp_id]
    | insert j S _ ih =>
      have hj : arcOp z X X' hN (j : ℕ) (letterProjection v fun _ ↦ True) ψ₀ = ψ₀ := by
        have h₀ : arcOp z X X' hN (j : ℕ) (𝟙 _ - letterProjection v fun _ ↦ True) ψ₀ = 0 :=
          (Submodule.mem_iInf _).1 hψ (j : ℕ)
        have h₁ := LinearMap.congr_fun (arcOp_add z X X' hN (j : ℕ)
          (𝟙 _ - letterProjection v fun _ ↦ True) (letterProjection v fun _ ↦ True)) ψ₀
        rw [sub_add_cancel, arcOp_id, LinearMap.add_apply, h₀, zero_add] at h₁
        exact h₁.symm
      have hu (u) : arcOp z X X' hN (j : ℕ) (letterProjection v fun _ ↦ True)
          ((ψ₀ ≫ (word u)†) ≫ word u) = if (u j).isSome then (ψ₀ ≫ (word u)†) ≫ word u else 0 := by
        obtain ⟨Ψ, hΨ⟩ := exists_windowVec_eq z X' hN (j : ℕ) hz (withRest v) u _ _ (fun _ ↦ rfl)
          fun _ ↦ rfl
        rw [hΨ, arcOp_windowVec, objectWord_one_withRest_comp v hv, site_zero hN j]
        split_ifs
        · rfl
        · exact windowVec_zero ..
      calc
        ψ₀ = arcOp z X X' hN (j : ℕ) (letterProjection v fun _ ↦ True) ψ₀ := hj.symm
        _ = ∑ u with ∀ i ∈ S, (u i).isSome,
            if (u j).isSome then (ψ₀ ≫ (word u)†) ≫ word u else 0 := by
          conv_lhs => rw [ih, map_sum]
          exact Finset.sum_congr rfl fun u _ ↦ hu u
        _ = _ := by
          rw [← Finset.sum_filter, Finset.filter_filter]
          refine Finset.sum_congr (Finset.filter_congr fun u _ ↦ ?_) fun _ _ ↦ rfl
          rw [Finset.forall_mem_insert, and_comm]
  have e : ψ = ∑ u with ∀ j ∈ Finset.univ, (u j).isSome,
    (show RingSpace z a' X (n * R) from (ψ₀ ≫ (word u)†) ≫ word u) := key Finset.univ
  rw [e]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  have hu' (i) : ∃ l, u i = some l := Option.isSome_iff_exists.1 <|
    (Finset.mem_filter.1 hu).2 i (Finset.mem_univ i)
  choose u' hu' using hu'
  obtain rfl := funext hu'
  exact Submodule.mem_iSup_of_mem (fun i ↦ (u' i).1) <| Submodule.subset_span
    ⟨fun i ↦ (u' i).2, _, rfl⟩

end standard

end Center

end CategoryTheory
