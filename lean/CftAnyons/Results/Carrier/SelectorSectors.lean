/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockSelector
public import CftAnyons.Results.Carrier.ClockWords
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Positivity and invariant support of clock selectors and hopping -/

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

end CftAnyons.Selector
