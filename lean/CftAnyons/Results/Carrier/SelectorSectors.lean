/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockSelector
public import CftAnyons.ForMathlib.LoewnerForm
public import CftAnyons.Results.Carrier.ClockWords
public import CftAnyons.Results.Carrier.SelectorSectors.PathForm
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Positivity and invariant support of clock selectors and hopping

The section `Sectors` has consequences that several modules use: the sectors of prescribed mark
counts, the splitting of the selector Hamiltonian into its parts, and the splitting of the selector
form on one mark into a legal and an illegal part.
-/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons.Selector

private theorem selectorRows_nonneg {Q : Type*} [Fintype Q] {n : ℕ}
    {F : (Fin n → ClockLetter Q n) → Type*} [∀ w, NormedAddCommGroup (F w)]
    [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
    [∀ e, InnerProductSpace ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e) :
    (∑ e, (moveRow δ α β e).adjoint ∘L moveRow δ α β e).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun e _ ↦
    ContinuousLinearMap.isPositive_adjoint_comp_self (moveRow δ α β e)

private theorem violationDiag_nonneg {Q : Type*} [Fintype Q] {n : ℕ}
    {F : (Fin n → ClockLetter Q n) → Type*} [∀ w, NormedAddCommGroup (F w)]
    [∀ w, InnerProductSpace ℂ (F w)] :
    (blockDiag (fun w ↦ (violationCount w : ℂ) • (1 : F w →L[ℂ] F w))).IsPositive := by
  refine ⟨?_, fun x ↦ ?_⟩
  · intro x y
    change ⟪blockDiag (fun w ↦ (violationCount w : ℂ) • 1) x, y⟫_ℂ =
      ⟪x, blockDiag (fun w ↦ (violationCount w : ℂ) • 1) y⟫_ℂ
    simp only [PiLp.inner_apply, blockDiag_apply, smul_apply, one_apply_eq_self,
      inner_smul_left, inner_smul_right, map_natCast]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
    simp_rw [← Complex.ofReal_natCast, re_inner_blockDiag_real]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity

private theorem clockSelector_support {Q : Type*} [Fintype Q] {n : ℕ}
    {F : (Fin n → ClockLetter Q n) → Type*} [∀ w, NormedAddCommGroup (F w)]
    [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
    [∀ e, InnerProductSpace ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    (P : (Fin n → ClockLetter Q n) → Prop) (hP : ∀ e : MoveEdge Q n, P e.src ↔ P e.tgt)
    (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → P w) :
    ∀ w, clockSelector δ α β x w ≠ 0 → P w := by
  classical
  intro w hw
  by_contra h
  have hxw : x w = 0 := not_imp_comm.mp (hx w) h
  have hrow (e : MoveEdge Q n) :
      ((moveRow δ α β e).adjoint (moveRow δ α β e x)) w = 0 := by
    by_cases he : P e.src
    · have hsrc : e.src ≠ w := fun hh ↦ h (hh ▸ he)
      have htgt : e.tgt ≠ w := fun hh ↦ h (hh ▸ (hP e).mp he)
      let y := (moveRow δ α β e).adjoint (moveRow δ α β e x)
      have hy : moveRow δ α β e (PiLp.single 2 w (y w)) = 0 := by
        simp [moveRow, PiLp.single_eq_of_ne _ hsrc, PiLp.single_eq_of_ne _ htgt]
      have hinner : ⟪PiLp.single 2 w (y w), y⟫_ℂ = 0 := by
        change ⟪_, (moveRow δ α β e).adjoint _⟫_ℂ = 0
        rw [ContinuousLinearMap.adjoint_inner_right, hy, inner_zero_left]
      exact inner_self_eq_zero.mp (by simpa only [PiLp.inner_single_left] using hinner)
    · have hsrc : x e.src = 0 := not_imp_comm.mp (hx _) he
      have htgt : x e.tgt = 0 := not_imp_comm.mp (hx _) (fun hh ↦ he ((hP e).mpr hh))
      have hr : moveRow δ α β e x = 0 := by simp [moveRow, hsrc, htgt]
      simp [hr]
  apply hw
  change blockDiag (fun u ↦ (violationCount u : ℂ) • 1) x w +
    ((∑ e, (moveRow δ α β e).adjoint ∘L moveRow δ α β e) x).ofLp w = 0
  simp only [blockDiag_apply, hxw, map_zero, zero_add, sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, hrow, Finset.sum_const_zero]

private theorem moveEdge_legal_iff {Q : Type*} {n : ℕ} (hn : 2 ≤ n) (e : MoveEdge Q n) :
    (markCount e.src = 1 ∧ IsClockWord e.src) ↔ (markCount e.tgt = 1 ∧ IsClockWord e.tgt) := by
  rw [markCount_eq_one_iff, markCount_eq_one_iff]
  constructor
  · rintro ⟨⟨j, hj⟩, hw⟩
    have hh := ClockWords.moves hn e.src hw j hj e.1.2.1 e.1.2.2.1 e.1.2.2.2
      (Or.inl e.2)
    exact ⟨⟨j, hh.2⟩, hh.1⟩
  · rintro ⟨⟨j, hj⟩, hw⟩
    have hm : ClockLetter.Move (e.src e.1.2.1, e.src (finRotate n e.1.2.1))
        (e.tgt e.1.2.1, e.tgt (finRotate n e.1.2.1)) := e.tgt_pair.symm ▸ e.2
    have hh := ClockWords.moves hn e.tgt hw j hj e.1.2.1
      (e.src e.1.2.1) (e.src (finRotate n e.1.2.1)) (Or.inr hm)
    let w := replacePair e.tgt e.1.2.1 (e.src e.1.2.1, e.src (finRotate n e.1.2.1))
    change IsClockWord w ∧ (∀ i, (w i).IsMark ↔ i = j) at hh
    dsimp only [w] at hh
    rw [e.replacePair_tgt] at hh
    exact ⟨⟨j, hh.2⟩, hh.1⟩

private theorem violationCount_pos {Q : Type*} {n : ℕ} {w : Fin n → ClockLetter Q n}
    (hw : ¬ IsClockWord w) : 0 < violationCount w := by
  obtain ⟨i, hi⟩ := not_forall.mp hw
  exact Finite.card_pos_iff.mpr ⟨⟨i, hi⟩⟩

-- The selector interfaces require decidable equality on labels uniformly with mark hopping.
set_option linter.unusedDecidableInType false in
/-- The clock selector is positive. `module: selector-sectors.nonneg` -/
theorem clockSelector_nonneg
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
    [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    : (0 : PiLp 2 F →L[ℂ] PiLp 2 F) ≤ clockSelector δ α β := by
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (violationDiag_nonneg.add (selectorRows_nonneg δ α β))

set_option linter.unusedDecidableInType false in
/-- The clock selector preserves the sector with the specified mark sites.
`module: selector-sectors.marks` -/
theorem clockSelector_preserves_marks
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
    [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    (A : Set (Fin n)) (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → ∀ t, (w t).IsMark ↔ t ∈ A) :
    ∀ w, clockSelector δ α β x w ≠ 0 → ∀ t, (w t).IsMark ↔ t ∈ A := by
  exact clockSelector_support δ α β _ (fun e ↦ by
    simp only [e.isMark_tgt_iff]) x hx

-- The interface includes the selector row parameters in this hopping statement.
set_option linter.unusedVariables false in
/-- Mark hopping preserves every mark-count sector. `module: selector-sectors.count` -/
theorem markHopping_preserves_count
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
    [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (k : ℕ) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → markCount w = k) : ∀ w, markHopping p h x w ≠ 0 → markCount w = k := by
  classical
  intro w hw
  by_contra hkw
  have hxw : x w = 0 := not_imp_comm.mp (hx _) hkw
  have hblock (a b : Fin n → ClockLetter Q n) (hab : markCount a = markCount b)
      (T : F a →L[ℂ] F b) : blockOp a b T x w = 0 := by
    rw [blockOp_apply]
    by_cases hwb : w = b
    · subst w
      rw [PiLp.single_eq_same, not_imp_comm.mp (hx _) (fun ha ↦ hkw (hab ▸ ha)), map_zero]
    · exact PiLp.single_eq_of_ne _ hwb _
  apply hw
  let T (e : HopEdge Q n) := p e.1.2.2 • blockOp e.src e.tgt (h e)
  change blockDiag (fun u ↦ ((2 * (markCount u : ℝ) -
    ((markCount u : ℝ) - 1) / (n : ℝ) ^ 2 : ℝ) : ℂ) • 1) x w -
      ((∑ e, (T e + (T e).adjoint)) x).ofLp w = 0
  simp only [T, blockDiag_apply, hxw, map_zero, sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    add_apply, map_smulₛₗ, blockOp_adjoint, smul_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, hblock _ _ (HopEdge.markCount_tgt _).symm,
    hblock _ _ (HopEdge.markCount_tgt _), smul_zero, add_zero, Finset.sum_const_zero, sub_zero]

set_option linter.unusedDecidableInType false in
/-- The clock selector preserves legal words with one mark. `module: selector-sectors.legal` -/
theorem clockSelector_preserves_legal
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
    [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    (hn : 2 ≤ n) (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w = 1 ∧ IsClockWord w) :
    ∀ w, clockSelector δ α β x w ≠ 0 → markCount w = 1 ∧ IsClockWord w := by
  exact clockSelector_support δ α β _ (moveEdge_legal_iff hn) x hx

-- The bound holds without the interface's size hypothesis.
set_option linter.unusedDecidableInType false in
set_option linter.unusedVariables false in
/-- The violation term bounds the selector from below on illegal one-mark words.
`module: selector-sectors.illegal` -/
theorem le_clockSelector_of_illegal
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
    [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    (hn : 2 ≤ n) (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w = 1 ∧ ¬ IsClockWord w) :
    ‖x‖ ^ 2 ≤ RCLike.re ⟪x, clockSelector δ α β x⟫_ℂ := by
  have hD : ‖x‖ ^ 2 ≤
      RCLike.re ⟪x, blockDiag (fun w ↦ (violationCount w : ℂ) • 1) x⟫_ℂ := by
    simp_rw [← Complex.ofReal_natCast, re_inner_blockDiag_real]
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro w _
    by_cases h : x w = 0
    · simp [h]
    · have hc : (1 : ℝ) ≤ (violationCount w : ℝ) := by
        exact_mod_cast violationCount_pos (hx w h).2
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x w‖)
  unfold clockSelector
  rw [add_apply, inner_add_right, map_add]
  exact hD.trans (le_add_of_nonneg_right ((selectorRows_nonneg δ α β).re_inner_nonneg_right x))

section Sectors

open ContinuousLinearMap

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
  [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
  [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
  [∀ e, InnerProductSpace ℂ (M e)] [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]

/-- An operator that keeps every sector of a labelling of the summands keeps every union of such
sectors. -/
private theorem apply_ne_zero_of_label {W : Type*} [Finite W] {E : W → Type*}
    [∀ w, NormedAddCommGroup (E w)] [∀ w, InnerProductSpace ℂ (E w)] {α : Type*}
    (f : W → α) (T : PiLp 2 E →L[ℂ] PiLp 2 E)
    (hT : ∀ a (x : PiLp 2 E), (∀ w, x w ≠ 0 → f w = a) → ∀ w, T x w ≠ 0 → f w = a)
    (P : α → Prop) (x : PiLp 2 E) (hx : ∀ w, x w ≠ 0 → P (f w)) :
    ∀ w, T x w ≠ 0 → P (f w) := by
  classical
  have := Fintype.ofFinite W
  let r (a : α) : PiLp 2 E := WithLp.toLp 2 fun w ↦ if f w = a then x w else 0
  have hr : x = ∑ a ∈ Finset.univ.image f, r a := by
    ext w
    rw [PiLp.sum_apply, Finset.sum_eq_single (f w) (fun a _ ha ↦ by simp [r, Ne.symm ha])
      (by simp)]
    simp [r]
  intro w hw
  rw [hr, map_sum, PiLp.sum_apply] at hw
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hfa := hT a (r a) (fun w' h ↦ by by_contra hne; simp [r, hne] at h) w ha
  obtain ⟨w', hw'⟩ : ∃ w', r a w' ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact ha (by rw [show r a = 0 from PiLp.ext h, map_zero]; rfl)
  have hfw' : f w' = a := by by_contra hne; simp [r, hne] at hw'
  have hxw' : x w' ≠ 0 := by simpa [r, hfw'] using hw'
  rw [hfa, ← hfw']
  exact hx w' hxw'

omit [Fintype Q] [DecidableEq Q] [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)] in
/-- The vectors supported on words whose mark counts satisfy `P` form a subspace. -/
theorem exists_markSector (P : ℕ → Prop) :
    ∃ V : Submodule ℂ (PiLp 2 F), ∀ x, x ∈ V ↔ ∀ w, x w ≠ 0 → P (markCount w) :=
  ⟨{ carrier := {x | ∀ w, x w ≠ 0 → P (markCount w)}
     add_mem' := fun {x y} hx hy w h ↦ by
       by_cases hxw : x w = 0
       · exact hy w (by simpa [hxw] using h)
       · exact hx w hxw
     zero_mem' := fun w h ↦ absurd rfl h
     smul_mem' := fun c x hx w h ↦ hx w fun h' ↦ h (by simp [h']) }, fun _ ↦ Iff.rfl⟩

omit [DecidableEq Q] in
/-- The clock selector keeps every sector of prescribed mark counts. -/
theorem clockSelector_apply_ne_zero (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e)
    (β : ∀ e, F e.tgt →L[ℂ] M e) (P : ℕ → Prop) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → P (markCount w)) :
    ∀ w, clockSelector δ α β x w ≠ 0 → P (markCount w) := by
  classical
  let f (w : Fin n → ClockLetter Q n) : Finset (Fin n) := Finset.univ.filter fun t ↦ (w t).IsMark
  have hf (w : Fin n → ClockLetter Q n) : markCount w = (f w).card := by
    rw [markCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset (w : Fin n → ClockLetter Q n) (a : Finset (Fin n)) :
      f w = a ↔ ∀ t, (w t).IsMark ↔ t ∈ (a : Set (Fin n)) := by
    simp [f, Finset.ext_iff]
  intro w hw
  rw [hf]
  refine apply_ne_zero_of_label f _ (fun a y hy w hw ↦ ?_) (fun a ↦ P a.card) x
    (fun w hw ↦ by rw [← hf]; exact hx w hw) w hw
  exact (hset w a).mpr <| clockSelector_preserves_marks δ α β (a : Set (Fin n)) y
    (fun w' h ↦ (hset w' a).mp (hy w' h)) w hw

omit [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
  [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)] in
/-- Mark hopping keeps every sector of prescribed mark counts. -/
theorem markHopping_apply_ne_zero (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (P : ℕ → Prop) (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → P (markCount w)) :
    ∀ w, markHopping p h x w ≠ 0 → P (markCount w) :=
  apply_ne_zero_of_label markCount _ (fun k y hy ↦
    markHopping_preserves_count (M := fun _ ↦ ℂ) 0 0 0 p h k y hy) P x hx

/-- The selector assembly `A₁ C + A₂ (G - b) + blockDiag κ` keeps every sector of prescribed mark
counts. -/
theorem selector_apply_ne_zero (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e)
    (β : ∀ e, F e.tgt →L[ℂ] M e) (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (κ : ∀ w, F w →L[ℂ] F w) (A₁ A₂ b : ℝ) (P : ℕ → Prop) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → P (markCount w)) :
    ∀ w, (A₁ • clockSelector δ α β + A₂ • (markHopping p h - b • 1) + blockDiag κ) x w ≠ 0 →
      P (markCount w) := by
  intro w hw
  by_contra hP
  have hC := not_imp_comm.mp (clockSelector_apply_ne_zero δ α β P x hx w) hP
  have hG := not_imp_comm.mp (markHopping_apply_ne_zero p h P x hx w) hP
  have hx' := not_imp_comm.mp (hx w) hP
  apply hw
  simp [hC, hG, hx']

omit [DecidableEq Q] [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)] in
/-- The form of the selector assembly splits into the forms of its parts. -/
theorem re_inner_selector (C G B : PiLp 2 F →L[ℂ] PiLp 2 F) (A₁ A₂ b : ℝ) (x : PiLp 2 F) :
    RCLike.re ⟪x, (A₁ • C + A₂ • (G - b • 1) + B) x⟫_ℂ =
      A₁ * RCLike.re ⟪x, C x⟫_ℂ + A₂ * (RCLike.re ⟪x, G x⟫_ℂ - b * ‖x‖ ^ 2) +
        RCLike.re ⟪x, B x⟫_ℂ := by
  rw [add_apply, add_apply, inner_add_right, inner_add_right, map_add, map_add,
    re_inner_real_smul_apply, re_inner_real_smul_apply, sub_apply, inner_sub_right, map_sub,
    re_inner_real_smul_one_apply]

variable {δ : ℝ} {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e}

omit [DecidableEq Q] [∀ w, FiniteDimensional ℂ (F w)] [∀ e, FiniteDimensional ℂ (M e)] in
/-- The clock selector annihilates exactly the zeros of its form. -/
theorem selector_eq_zero_iff_form (x : PiLp 2 F) :
    clockSelector δ α β x = 0 ↔ RCLike.re ⟪x, clockSelector δ α β x⟫_ℂ = 0 := by
  constructor
  · intro h
    simp [h]
  · intro h
    let a (w : Fin n → ClockLetter Q n) : ℝ := violationCount w * ‖x w‖ ^ 2
    let b (e : MoveEdge Q n) := ‖moveRow δ α β e x‖ ^ 2
    have ha (w) : 0 ≤ a w := by dsimp [a]; positivity
    have hb (e) : 0 ≤ b e := sq_nonneg _
    have hs : ∑ w, a w + ∑ e, b e = 0 := by
      simpa only [clockSelector, add_apply, inner_add_right, map_add, ← Complex.ofReal_natCast,
        re_inner_blockDiag_real, sum_apply, inner_sum, map_sum,
        ← apply_norm_sq_eq_inner_adjoint_right] using h
    have hna : 0 ≤ ∑ w, a w := Finset.sum_nonneg fun w _ ↦ ha w
    have hnb : 0 ≤ ∑ e, b e := Finset.sum_nonneg fun e _ ↦ hb e
    have hsa : ∑ w, a w = 0 := by linarith
    have hsb : ∑ e, b e = 0 := by linarith
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ ha w).mp hsa
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hb e).mp hsb
    have hz (e : MoveEdge Q n) : moveRow δ α β e x = 0 := by
      simpa [b] using h₂ e (Finset.mem_univ e)
    have hd : blockDiag (fun w ↦ (violationCount w : ℂ) • 1) x = 0 := by
      ext w
      rcases mul_eq_zero.mp (h₁ w (Finset.mem_univ w)) with h | h <;> simp_all [a]
    simp [clockSelector, hd, sum_apply, hz]

omit [DecidableEq Q] in
/-- The selector form of a vector with one mark is the form of its legal part `b` plus the form of
its illegal part `x - b`, and the latter is at least the squared norm of `x - b`. -/
theorem split_one_mark (hn : 2 ≤ n) (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w = 1) :
    ∃ b : PiLp 2 F, (∀ w, IsClockWord w → b w = x w) ∧ (∀ w, ¬ IsClockWord w → b w = 0) ∧
      (∀ w, b w ≠ 0 → markCount w = 1 ∧ IsClockWord w) ∧
      ‖x - b‖ ^ 2 ≤ RCLike.re ⟪x - b, clockSelector δ α β (x - b)⟫_ℂ ∧
      ‖x‖ ^ 2 = ‖b‖ ^ 2 + ‖x - b‖ ^ 2 ∧
      RCLike.re ⟪x, clockSelector δ α β x⟫_ℂ = RCLike.re ⟪b, clockSelector δ α β b⟫_ℂ +
        RCLike.re ⟪x - b, clockSelector δ α β (x - b)⟫_ℂ := by
  classical
  let b : PiLp 2 F := WithLp.toLp 2 fun w ↦ if IsClockWord w then x w else 0
  let d := x - b
  let C := clockSelector δ α β
  have hb (w) : b w = if IsClockWord w then x w else 0 := rfl
  have hd (w) : d w = if IsClockWord w then 0 else x w := by
    change x w - b w = _
    rw [hb]
    split <;> simp
  have hb' (w) (h : b w ≠ 0) : markCount w = 1 ∧ IsClockWord w := by
    by_cases hw : IsClockWord w
    · exact ⟨hx w (by simpa only [hb, ite_eq_left hw] using h), hw⟩
    · exact False.elim (h (by rw [hb, ite_eq_right hw]))
  have hd' (w) (h : d w ≠ 0) : markCount w = 1 ∧ ¬ IsClockWord w := by
    by_cases hw : IsClockWord w
    · exact False.elim (h (by rw [hd, ite_eq_left hw]))
    · exact ⟨hx w (by simpa only [hd, ite_eq_right hw] using h), hw⟩
  have hbd : ⟪b, d⟫_ℂ = 0 := PiLp.inner_eq_zero_of_disjoint fun w ↦ by
    by_cases hw : IsClockWord w
    · exact Or.inr (by simp [hd, hw])
    · exact Or.inl (by simp [hb, hw])
  have hCd : ⟪C b, d⟫_ℂ = 0 := PiLp.inner_eq_zero_of_disjoint fun w ↦ by
    by_cases hw : IsClockWord w
    · exact Or.inr (by simp [hd, hw])
    · exact Or.inl (by by_contra h; exact hw ((clockSelector_preserves_legal δ α β hn b hb' w h).2))
  have hs := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (clockSelector_nonneg δ α β)).isSymmetric
  have hbC : ⟪b, C d⟫_ℂ = 0 := (hs b d).symm.trans hCd
  have hx' : b + d = x := by dsimp [d]; abel
  refine ⟨b, fun w hw ↦ by rw [hb, ite_eq_left hw], fun w hw ↦ by rw [hb, ite_eq_right hw], hb',
    le_clockSelector_of_illegal δ α β hn d hd', ?_, ?_⟩
  · change ‖x‖ ^ 2 = ‖b‖ ^ 2 + ‖d‖ ^ 2
    calc
      ‖x‖ ^ 2 = ‖b + d‖ ^ 2 := by rw [hx']
      _ = _ := by
        simpa only [pow_two] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ hbd
  · change RCLike.re ⟪x, C x⟫_ℂ = RCLike.re ⟪b, C b⟫_ℂ + RCLike.re ⟪d, C d⟫_ℂ
    calc
      RCLike.re ⟪x, C x⟫_ℂ = RCLike.re ⟪b + d, C (b + d)⟫_ℂ := by rw [hx']
      _ = _ := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, hbC, add_zero,
          ← inner_conj_symm d (C b), hCd]
        simp

end Sectors

end CftAnyons.Selector
