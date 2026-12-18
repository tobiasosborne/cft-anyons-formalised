/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockKernelVector
public import CftAnyons.Results.Carrier.SelectorSectors
public import CftAnyons.Results.Carrier.ClockGapSpin

/-! # The kernel and gap of the clock selector on one mark -/

@[expose] public section

open scoped TensorProduct InnerProductSpace BigOperators
open ContinuousLinearMap

namespace CftAnyons.Selector

noncomputable section

variable {Q : Type*} {n : ℕ}

private theorem rotate_add [NeZero n] (j t : Fin n) :
    finRotate n (j + t) = j + finRotate n t := by
  simp [finRotate_apply, add_assoc]

private theorem isClockWord_iff_path (hn : 2 ≤ n) {w : Fin n → ClockLetter Q n}
    (hw : markCount w = 1) : IsClockWord w ↔ ∃ j q s, w = clockPathWord q j s := by
  obtain ⟨j, hj⟩ := markCount_eq_one_iff.mp hw
  let : NeZero n := j.neZero
  let v : Fin n → ClockLetter Q n := fun t ↦ w (j + t)
  have hc : IsClockWord w ↔ IsClockWord v := by
    constructor
    · intro h t
      simpa only [v, rotate_add] using h (j + t)
    · intro h t
      simpa only [v, ← rotate_add, add_sub_cancel] using h (t - j)
  have h := (ClockWords.classify hn v (by simpa [v] using (hj j).2 rfl)
    (fun t ht ht' ↦ ht (congrArg Fin.val (add_left_cancel
      (((hj (j + t)).1 ht').trans (add_zero j).symm))))).1
  rw [hc, h]
  constructor
  · rintro ⟨(q | ⟨q, y⟩) | (q | ⟨q, k⟩), he⟩
    all_goals
      have hh (t : Fin n) := congrFun he (t - j)
      simp only [v, add_sub_cancel] at hh
    · exact ⟨j, q, .idle, funext fun t ↦ hh t⟩
    · exact ⟨j, q, .sweep ⟨y.val - 1, by have := y.property; omega⟩,
        funext fun t ↦ by simpa [clockPathWord, Nat.sub_add_cancel y.property.1] using hh t⟩
    · exact ⟨j, q, .done, funext fun t ↦ hh t⟩
    · refine ⟨j, q, .branch ⟨k.val - 1, by have := k.property; omega⟩, funext fun t ↦ ?_⟩
      simpa [clockPathWord, Nat.sub_add_cancel k.property.1] using hh t
  · rintro ⟨j', q, s, rfl⟩
    have hj' := (clockPathWord_isMark_iff q j' s j).1 ((hj j).2 rfl)
    subst j'
    have hv (t : Fin n) : v t = clockPathWord q 0 s t := clockPathWord_add q j t s
    cases s with
    | idle => exact ⟨.inl (.inl q), funext fun t ↦ by simp [hv, clockPathWord]⟩
    | done => exact ⟨.inr (.inl q), funext fun t ↦ by simp [hv, clockPathWord]⟩
    | sweep y =>
        exact ⟨.inl (.inr (q, ⟨y.val + 1, by omega, by have := y.isLt; omega⟩)),
          funext fun t ↦ by simp [hv, clockPathWord]⟩
    | branch k =>
        exact ⟨.inr (.inr (q, ⟨k.val + 1, by omega, by have := k.isLt; omega⟩)),
          funext fun t ↦ by simp [hv, clockPathWord]⟩

private theorem path_inj {q q' : Q} {j j' : Fin n} {s s' : ClockStep n}
    (h : clockPathWord q j s = clockPathWord q' j' s') : j = j' ∧ q = q' ∧ s = s' := by
  have hj : j = j' := (clockPathWord_isMark_iff q' j' s' j).mp
    (h ▸ (clockPathWord_isMark_iff q j s j).mpr rfl)
  subst j'
  let : NeZero n := j.neZero
  have he := congrFun h j
  have hq : q = q' := by
    cases s <;> cases s' <;>
      simp only [clockPathWord, sub_self, Fin.val_zero, ↓reduceIte, ↓reduceDIte] at he <;>
      cases he <;> rfl
  subst q'
  exact ⟨rfl, rfl, (clockPathWord_inj.mp h).2⟩

private abbrev EdgeStep (r : ℕ) := Unit ⊕ Fin r ⊕ Unit ⊕ Unit ⊕ Fin r

private def edgeSource {r : ℕ} : EdgeStep r → ClockStep (r + 2)
  | .inl _ => .idle
  | .inr (.inl y) => .sweep y.castSucc
  | .inr (.inr (.inl _)) => .done
  | .inr (.inr (.inr (.inl _))) => .idle
  | .inr (.inr (.inr (.inr k))) => .branch k.castSucc

private def edgeTarget {r : ℕ} : EdgeStep r → ClockStep (r + 2)
  | .inl _ => .sweep ⟨0, by omega⟩
  | .inr (.inl y) => .sweep y.succ
  | .inr (.inr (.inl _)) => .sweep (Fin.last r)
  | .inr (.inr (.inr (.inl _))) => .branch ⟨0, by omega⟩
  | .inr (.inr (.inr (.inr k))) => .branch k.succ

private def edgeOffset {r : ℕ} : EdgeStep r → Fin (r + 2)
  | .inl _ | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inl y) | .inr (.inr (.inr (.inr y))) => y.succ.castSucc
  | .inr (.inr (.inl _)) => Fin.last (r + 1)

private def edgePair {r : ℕ} (q : Q) : EdgeStep r → ClockLetter Q (r + 2) × ClockLetter Q (r + 2)
  | .inl _ => (.A q, .H q)
  | .inr (.inl _) => (.L q, .H q)
  | .inr (.inr (.inl _)) => (.H q, .A q)
  | .inr (.inr (.inr (.inl _))) => (.P q, .G q 1 (by omega) (by omega))
  | .inr (.inr (.inr (.inr k))) =>
      (.D q (k.val + 1) (by omega) (by have := k.isLt; omega),
        .G q (k.val + 2) (by omega) (by have := k.isLt; omega))

private def pathEdge {r : ℕ} (j : Fin (r + 2)) (q : Q) (s : EdgeStep r) :
    MoveEdge Q (r + 2) := by
  refine ⟨⟨clockPathWord q j (edgeSource s), j + edgeOffset s, edgePair q s⟩, ?_⟩
  change ClockLetter.Move (clockPathWord q j _ (j + edgeOffset s),
    clockPathWord q j _ (finRotate _ (j + edgeOffset s))) _
  have hn (t : Fin (r + 2)) (ht : t.val + 1 < r + 2) :
      (finRotate _ t).val = t.val + 1 := by rw [val_finRotate, Nat.mod_eq_of_lt ht]
  rw [rotate_add, clockPathWord_add, clockPathWord_add]
  rcases s with _ | y | _ | _ | k
  · simpa [edgeSource, edgeOffset, edgePair, clockPathWord] using
      (ClockLetter.Move.b0r_ah (n := r + 2) q)
  · have hy := y.isLt
    have hr := hn (y.succ.castSucc : Fin (r + 2)) (by simp)
    simp only [edgeSource, edgeOffset, edgePair, clockPathWord, sub_zero, hr,
      Fin.val_castSucc, Fin.val_succ]
    simpa using (ClockLetter.Move.hr_lh (n := r + 2) q)
  · simpa [edgeSource, edgeOffset, edgePair, clockPathWord] using
      (ClockLetter.Move.lb1_ha (n := r + 2) q)
  · simpa [edgeSource, edgeOffset, edgePair, clockPathWord] using
      (ClockLetter.Move.b0r_pg q (by omega : 2 ≤ r + 2))
  · have hk := k.isLt
    have hr := hn (k.succ.castSucc : Fin (r + 2)) (by simp)
    simp only [edgeSource, edgeOffset, edgePair, clockPathWord, sub_zero, hr,
      Fin.val_castSucc, Fin.val_succ]
    simpa using (ClockLetter.Move.gr_dg (n := r + 2) q (i := k.val + 1) (by omega) (by omega))

private theorem pathEdge_tgt {r : ℕ} (j : Fin (r + 2)) (q : Q) (s : EdgeStep r) :
    (pathEdge j q s).tgt = clockPathWord q j (edgeTarget s) := by
  funext t
  change replacePair (clockPathWord q j (edgeSource s)) (j + edgeOffset s) (edgePair q s) t = _
  rw [show t = j + (t - j) from (add_sub_cancel j t).symm]
  generalize t - j = d
  simp only [replacePair, Function.update_apply, rotate_add, add_right_inj, clockPathWord_add]
  generalize hd : d.val = a
  have ha : a < r + 2 := hd ▸ d.isLt
  have hn (b : Fin (r + 2)) (hb : b.val + 1 < r + 2) :
      (finRotate _ b).val = b.val + 1 := by rw [val_finRotate, Nat.mod_eq_of_lt hb]
  have hl : (finRotate _ (Fin.last (r + 1))).val = 0 := by simp
  rcases s with _ | y | _ | _ | k
  all_goals simp only [edgeSource, edgeOffset, edgeTarget, edgePair, clockPathWord, sub_zero,
    Fin.ext_iff, hd, Fin.val_zero, Fin.val_last, Fin.val_succ, Fin.val_castSucc]
  · rw [hn _ (by simp)]
    norm_num
    repeat' first | rfl | omega | split
  · have hy := y.isLt
    rw [hn _ (by simp)]
    simp only [Fin.val_castSucc, Fin.val_succ]
    repeat' first | rfl | omega | split
  · rw [hl]
    repeat' first | rfl | omega | split
  · rw [hn _ (by simp)]
    norm_num
    repeat' first | rfl | omega | split
  · have hk := k.isLt
    rw [hn _ (by simp)]
    simp only [Fin.val_castSucc, Fin.val_succ]
    repeat' first | rfl | omega | split
    congr 1; omega

private theorem pathWord_eq_B1_iff {q p : Q} {j t : Fin n} {s : ClockStep n} :
    clockPathWord q j s t = .B1 p ↔ s = .done ∧ t = j ∧ q = p := by
  let : NeZero n := j.neZero
  have ht : ((t - j : Fin n) : ℕ) = 0 ↔ t = j := by rw [Fin.val_eq_zero_iff, sub_eq_zero]
  rw [← ht]
  cases s <;> simp only [clockPathWord] <;> split_ifs <;> simp_all

private theorem pathWord_eq_H {q p : Q} {j t : Fin n} {s : ClockStep n}
    (h : clockPathWord q j s t = .H p) :
    ∃ y, s = .sweep y ∧ ((t - j : Fin n) : ℕ) = y.val + 1 ∧ q = p := by
  cases s <;> simp only [clockPathWord] at h <;> split_ifs at h; simp_all

private theorem pathWord_eq_G {q p : Q} {j t : Fin n} {s : ClockStep n} {i : ℕ} {hi hn}
    (h : clockPathWord q j s t = .G p i hi hn) :
    ∃ k, s = .branch k ∧ ((t - j : Fin n) : ℕ) = k.val + 1 ∧ i = k.val + 1 ∧ q = p := by
  cases s <;> simp only [clockPathWord] at h <;> split_ifs at h; simp_all

private theorem pathEdge_of_src {r : ℕ} (e : MoveEdge Q (r + 2)) (j : Fin (r + 2)) (q : Q)
    (s : ClockStep (r + 2)) (hs : e.src = clockPathWord q j s) :
    ∃ a : EdgeStep r, pathEdge j q a = e := by
  let t := e.1.2.1
  let b := e.1.2.2
  have h := e.2
  change ClockLetter.Move (e.src t, e.src (finRotate _ t)) b at h
  rw [hs] at h
  generalize he : (clockPathWord q j s t, clockPathWord q j s (finRotate _ t)) = v at h
  have hfst := congrArg Prod.fst he
  have hsnd := congrArg Prod.snd he
  clear he
  generalize hb : b = v' at h
  have mk (a : EdgeStep r) (ha : edgeSource a = s) (ht : j + edgeOffset a = t)
      (hp : edgePair q a = v') : pathEdge j q a = e := by
    apply Subtype.ext
    change (clockPathWord q j (edgeSource a), j + edgeOffset a, edgePair q a) = (e.src, t, b)
    rw [ha, ht, hp, hs, hb]
  cases h with
  | b0r_ah p =>
      obtain ⟨rfl, ht, rfl⟩ := clockPathWord_eq_B0_iff.mp hfst
      exact ⟨.inl (), mk _ rfl (by simpa [edgeOffset] using ht.symm) rfl⟩
  | hr_lh p =>
      obtain ⟨y, rfl, ht, rfl⟩ := pathWord_eq_H hfst
      have hy : y.val < r := by
        by_contra! h
        have hyl : y.val = r := by have := y.isLt; omega
        have ht' : t - j = Fin.last (r + 1) := Fin.ext (by simpa [hyl] using ht)
        have hn : finRotate (r + 2) t = j := by
          rw [← add_sub_cancel j t, rotate_add, ht', finRotate_last, add_zero]
        simp [hn, clockPathWord] at hsnd
      let a : Fin r := ⟨y.val, hy⟩
      refine ⟨.inr (.inl a), mk _ (by congr 1) ?_ rfl⟩
      rw [← add_sub_cancel j t]
      exact congrArg (j + ·) (Fin.ext ht.symm)
  | lb1_ha p =>
      obtain ⟨rfl, ht, rfl⟩ := pathWord_eq_B1_iff.mp hsnd
      refine ⟨.inr (.inr (.inl ())), mk _ rfl ?_ rfl⟩
      apply (finRotate (r + 2)).injective
      rw [edgeOffset, rotate_add, finRotate_last, add_zero, ht]
  | b0r_pg p _ =>
      obtain ⟨rfl, ht, rfl⟩ := clockPathWord_eq_B0_iff.mp hfst
      exact ⟨.inr (.inr (.inr (.inl ()))), mk _ rfl (by simpa [edgeOffset] using ht.symm) rfl⟩
  | gr_dg p hi hh =>
      obtain ⟨k, rfl, ht, rfl, rfl⟩ := pathWord_eq_G hfst
      let a : Fin r := ⟨k.val, by omega⟩
      refine ⟨.inr (.inr (.inr (.inr a))), mk _ (by congr 1) ?_ rfl⟩
      rw [← add_sub_cancel j t]
      exact congrArg (j + ·) (Fin.ext ht.symm)

private theorem pathEdge_injective {r : ℕ} :
    Function.Injective (fun p : Fin (r + 2) × Q × EdgeStep r ↦ pathEdge p.1 p.2.1 p.2.2) := by
  rintro ⟨j, q, s⟩ ⟨j', q', s'⟩ h
  obtain ⟨rfl, rfl, hs⟩ := path_inj (congrArg MoveEdge.src h)
  have ht := (clockPathWord_inj.mp ((pathEdge_tgt j q s).symm.trans
    ((congrArg MoveEdge.tgt h).trans (pathEdge_tgt j q s')))).2
  rcases s with u | y | u | u | k <;> rcases s' with v | y' | v | v | k' <;>
    simp_all [edgeSource, edgeTarget, Fin.ext_iff]

private theorem pathEdge_of_tgt {r : ℕ} (e : MoveEdge Q (r + 2))
    (h : IsClockWord e.tgt) (hm : markCount e.tgt = 1) :
    ∃ p : Fin (r + 2) × Q × EdgeStep r, pathEdge p.1 p.2.1 p.2.2 = e := by
  obtain ⟨j, hj⟩ := markCount_eq_one_iff.mp hm
  have h' : ClockLetter.Move (e.src e.1.2.1, e.src (finRotate _ e.1.2.1))
      (e.tgt e.1.2.1, e.tgt (finRotate _ e.1.2.1)) := e.tgt_pair ▸ e.2
  have hsrc := ClockWords.moves (by omega) e.tgt h j hj e.1.2.1 _ _ (Or.inr h')
  change IsClockWord (replacePair e.tgt e.1.2.1 (e.src e.1.2.1, e.src (finRotate _ e.1.2.1))) ∧
    (∀ i, (replacePair e.tgt e.1.2.1 (e.src e.1.2.1, e.src (finRotate _ e.1.2.1)) i).IsMark ↔
      i = j) at hsrc
  rw [e.replacePair_tgt] at hsrc
  have hm' := markCount_eq_one_iff.mpr ⟨j, hsrc.2⟩
  obtain ⟨j', q, s, hs⟩ := (isClockWord_iff_path (by omega) hm').mp hsrc.1
  obtain ⟨a, ha⟩ := pathEdge_of_src e j' q s hs
  exact ⟨⟨j', q, a⟩, ha⟩

private theorem sum_on_image {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (p : A → B) (hp : Function.Injective p) (f : B → R) (hf : ∀ b, f b ≠ 0 → ∃ a, p a = b) :
    ∑ b, f b = ∑ a, f (p a) := by
  exact (Fintype.sum_of_injective p hp (fun a ↦ f (p a)) f
    (fun b hb ↦ by by_contra h; exact hb (hf b h)) (fun _ ↦ rfl)).symm

variable [Fintype Q] [DecidableEq Q]
  {F : (Fin n → ClockLetter Q n) → Type*} [∀ w, NormedAddCommGroup (F w)]
  [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
  [∀ e, InnerProductSpace ℂ (M e)] [∀ e, CompleteSpace (M e)]
  {δ : ℝ} {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e}

omit [Fintype Q] [DecidableEq Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem moveRow_apply' (e : MoveEdge Q n) (x : PiLp 2 F) :
    moveRow δ α β e x = β e (x e.tgt) - (e.weight δ : ℂ) • α e (x e.src) := rfl

omit [DecidableEq Q] in
private theorem selector_legal_form {r : ℕ} {F : (Fin (r + 2) → ClockLetter Q (r + 2)) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q (r + 2) → Type*} [∀ e, NormedAddCommGroup (M e)]
    [∀ e, InnerProductSpace ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → markCount w = 1 ∧ IsClockWord w) :
    RCLike.re ⟪x, clockSelector δ α β x⟫_ℂ =
      ∑ j : Fin (r + 2), ∑ q, ∑ a : EdgeStep r, ‖moveRow δ α β (pathEdge j q a) x‖ ^ 2 := by
  classical
  have hd : RCLike.re ⟪x, blockDiag (fun w ↦ (violationCount w : ℂ) • 1) x⟫_ℂ = 0 := by
    simp_rw [← Complex.ofReal_natCast, re_inner_blockDiag_real]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : x w = 0
    · simp [hw]
    · have h : IsEmpty {j // ¬ (w j).Adj (w (finRotate _ j))} :=
        ⟨fun j ↦ j.2 ((hx w hw).2 j)⟩
      rw [violationCount, Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
  unfold clockSelector
  rw [add_apply, inner_add_right, map_add, hd, zero_add]
  simp only [sum_apply, inner_sum, map_sum, ← apply_norm_sq_eq_inner_adjoint_right]
  rw [sum_on_image _ pathEdge_injective, Fintype.sum_prod_type]
  · exact Finset.sum_congr rfl fun j _ ↦ Fintype.sum_prod_type _
  · intro e he
    by_cases hs : x e.src = 0
    · have ht : x e.tgt ≠ 0 := fun ht ↦ he (by simp [moveRow_apply', hs, ht])
      exact pathEdge_of_tgt e (hx _ ht).2 (hx _ ht).1
    · obtain ⟨j, q, s, h⟩ := (isClockWord_iff_path (by omega) (hx _ hs).1).mp (hx _ hs).2
      obtain ⟨a, ha⟩ := pathEdge_of_src e j q s h
      exact ⟨⟨j, q, a⟩, ha⟩

section Chart

variable {q : Q} {E L G S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {i : E →ₗᵢ[ℂ] L} {d : G →ₗᵢ[ℂ] L} {m : ℕ} {hm : m ≤ n - 1} {Y : Fin m → Submodule ℂ S}
  (c : ClockPathChart δ α β q E L G S i d m hm Y)

private def blockForm (j : Fin n) (x : PiLp 2 F) : ℝ :=
  clockForm (i.rTensor S) (d.rTensor S) δ
    (c.idle j (x (clockPathWord q j .idle)))
    (fun y ↦ c.sweep j y (x (clockPathWord q j (.sweep y))))
    (c.done j (x (clockPathWord q j .done)))
    (fun k ↦ (c.branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k)))) : E ⊗[ℂ] S))

omit [Fintype Q] [DecidableEq Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem blockForm_nonneg (j : Fin n) (x : PiLp 2 F) : 0 ≤ blockForm c j x :=
  clockForm_nonneg _ _ _ _ _ _ _

omit [Fintype Q] [DecidableEq Q] in
private theorem blockForm_rows {r : ℕ} {F : (Fin (r + 2) → ClockLetter Q (r + 2)) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q (r + 2) → Type*} [∀ e, NormedAddCommGroup (M e)]
    [∀ e, InnerProductSpace ℂ (M e)] [∀ e, CompleteSpace (M e)]
    {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e}
    {hm : m ≤ r + 2 - 1} (c : ClockPathChart δ α β q E L G S i d m hm Y)
    (j : Fin (r + 2)) (x : PiLp 2 F) :
    ∑ a : EdgeStep r, ‖moveRow δ α β (pathEdge j q a) x‖ ^ 2 = blockForm c j x := by
  let a : EdgeStep r := .inl ()
  let b : EdgeStep r := .inr (.inr (.inl ()))
  let e : EdgeStep r := .inr (.inr (.inr (.inl ())))
  have h₁ := c.row_start j ⟨0, by omega⟩ rfl (pathEdge j q a) rfl (pathEdge_tgt j q a) x
  have h₂ (y : Fin r) := c.row_sweep j y.castSucc y.succ rfl (pathEdge j q (.inr (.inl y)))
    rfl (pathEdge_tgt j q (.inr (.inl y))) x
  have h₃ := c.row_done j (Fin.last r) rfl (pathEdge j q b) rfl (pathEdge_tgt j q b) x
  simp only [EdgeStep, Fintype.sum_sum_type, Fintype.sum_unique, default]
  change ‖moveRow δ α β (pathEdge j q a) x‖ ^ 2 + (_ + (‖moveRow δ α β (pathEdge j q b) x‖ ^ 2 +
    (‖moveRow δ α β (pathEdge j q e) x‖ ^ 2 + _))) = _
  change _ = ‖c.sweep j (0 : Fin (r + 1)) (x (clockPathWord q j (.sweep (0 : Fin (r + 1))))) -
    δ • i.rTensor S (c.idle j (x (clockPathWord q j .idle)))‖ at h₁
  rw [h₁, h₃]
  simp only [h₂]
  rcases c.length with hm0 | hmFull
  · subst m
    rw [c.row_absent j _ rfl _ (pathEdge_tgt j q e), blockForm, clockForm_succ_zero]
    have h₄ (k : Fin r) := c.row_absent j _ rfl _ (pathEdge_tgt j q (.inr (.inr (.inr (.inr k)))))
    simp only [h₄, zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero]
    ac_rfl
  · subst m
    have h₄ := c.row_branch j ⟨0, by omega⟩ rfl (pathEdge j q e) rfl (pathEdge_tgt j q e) x
    have h₅ (k : Fin r) := c.row_extend j k.castSucc k.succ rfl
      (pathEdge j q (.inr (.inr (.inr (.inr k))))) rfl (pathEdge_tgt j q _) x
    change _ = ‖(c.branch j (0 : Fin (r + 1))
      (x (clockPathWord q j (.branch (Fin.castLE hm (0 : Fin (r + 1)))))) : E ⊗[ℂ] S) -
      δ • c.idle j (x (clockPathWord q j .idle))‖ at h₄
    rw [h₄]
    simp only [h₅, blockForm, clockForm_succ_succ]
    ac_rfl

private theorem tensor_eq_tmul_of_mem_range {D : Submodule ℂ S} {A : Submodule ℂ E}
    (f₀ : E) (hA : ∀ a : A, ∃ t : ℂ, (a : E) = t • f₀)
    {f : E ⊗[ℂ] S} (hf : f ∈ (TensorProduct.mapIncl A D).range) :
    ∃ v : D, f = f₀ ⊗ₜ (v : S) := by
  obtain ⟨x, rfl⟩ := hf
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
      obtain ⟨t, ht⟩ := hA a
      exact ⟨t • v, by simp [TensorProduct.mapIncl, ht, TensorProduct.smul_tmul]⟩
  | add x y hx hy =>
      obtain ⟨v, hv⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨v + w, by simp [hv, hw, TensorProduct.tmul_add]⟩

variable [FiniteDimensional ℂ S]

private theorem zero_coordinates (hY : Antitone Y) (hδ : 0 < δ) (hn : 2 ≤ n) (f₀ : E) (g₀ : G)
    (hg₀ : d g₀ = i f₀) (hmatch : ∀ f g, i f = d g → ∃ t : ℂ, f = t • f₀)
    (f : E ⊗[ℂ] S) (u : Fin (n - 1) → L ⊗[ℂ] S) (g : G ⊗[ℂ] S)
    (w : ∀ k, ((Y k).subtype.lTensor E).range) :
    clockForm (i.rTensor S) (d.rTensor S) δ f u g (fun k ↦ (w k : E ⊗[ℂ] S)) = 0 ↔
      ∃ v : ↥(⨅ k, Y k), f = f₀ ⊗ₜ (v : S) ∧ (∀ y, u y = δ • (i f₀ ⊗ₜ (v : S))) ∧
        g = δ • (g₀ ⊗ₜ (v : S)) ∧ ∀ k, (w k : E ⊗[ℂ] S) = δ • (f₀ ⊗ₜ (v : S)) := by
  rw [ClockGapSpin.clockForm_eq_zero_iff i d hδ (by omega) Y hY]
  constructor
  · rintro ⟨hf, hg, hu, hw⟩
    obtain ⟨v, rfl⟩ := tensor_eq_tmul_of_mem_range f₀ (fun a ↦ by
      obtain ⟨b, hb⟩ := a.2
      exact hmatch a b hb.symm) hf
    refine ⟨v, rfl, fun y ↦ by simpa using hu y, (d.rTensor S).injective ?_, hw⟩
    rw [hg]
    simp [RCLike.real_smul_eq_coe_smul (K := ℂ), hg₀]
  · rintro ⟨v, rfl, hu, rfl, hw⟩
    refine ⟨⟨(⟨f₀, ⟨g₀, hg₀⟩⟩ : d.toLinearMap.range.comap i.toLinearMap) ⊗ₜ v, by simp⟩,
      ?_, ?_, hw⟩
    · simp [RCLike.real_smul_eq_coe_smul (K := ℂ), hg₀]
    · simpa using hu

include c in
omit [Fintype Q] [DecidableEq Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)]
  [FiniteDimensional ℂ S] in
private theorem branch_zero_of_le (j : Fin n) (k : Fin (n - 1)) (hk : m ≤ k.val)
    (x : F (clockPathWord q j (.branch k))) : x = 0 := by
  rcases c.length with h | h
  · exact (c.absent j k h).elim _ _
  · have := k.isLt
    omega

private theorem inner_symm_apply_left {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (U : A ≃ₗᵢ[ℂ] B) (a : B) (b : A) :
    ⟪U.symm a, b⟫_ℂ = ⟪a, U b⟫_ℂ := by rw [← U.inner_map_map, U.apply_symm_apply]

omit [FiniteDimensional ℂ S] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem inner_kernel_coordinates (f₀ : E) (g₀ : G) (j : Fin n)
    (v : ↥(⨅ k, Y k)) (x : PiLp 2 F) :
    let a : ℝ := (1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ))
    ⟪c.kernelVec f₀ g₀ j v, x⟫_ℂ =
      (a : ℂ) * (⟪f₀ ⊗ₜ (v : S), c.idle j (x (clockPathWord q j .idle))⟫_ℂ +
        ∑ y, (δ : ℂ) * ⟪i f₀ ⊗ₜ (v : S), c.sweep j y (x (clockPathWord q j (.sweep y)))⟫_ℂ +
        (δ : ℂ) * ⟪g₀ ⊗ₜ (v : S), c.done j (x (clockPathWord q j .done))⟫_ℂ +
        ∑ k, (δ : ℂ) * ⟪f₀ ⊗ₜ (v : S), (c.branch j k
          (x (clockPathWord q j (.branch (Fin.castLE hm k)))) : E ⊗[ℂ] S)⟫_ℂ) := by
  dsimp only
  rw [c.inner_kernelVec_left]
  congr 1
  have hI := inner_symm_apply_left (c.idle j) (f₀ ⊗ₜ (v : S)) (x _)
  have hS (y : Fin (n - 1)) := inner_symm_apply_left (c.sweep j y) (i f₀ ⊗ₜ (v : S)) (x _)
  have hD := inner_symm_apply_left (c.done j) (g₀ ⊗ₜ (v : S)) (x _)
  simp only [hI, hS, hD]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  nth_rw 1 [← (c.branch j k).symm_apply_apply (x (clockPathWord q j (.branch (Fin.castLE hm k))))]
  rw [ClockPathChart.inner_branch_symm_apply_apply]
  simp

omit [Fintype Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem blockForm_zero_iff (hδ : 0 < δ) (hn : 2 ≤ n) (f₀ : E) (g₀ : G)
    (hg₀ : d g₀ = i f₀) (hmatch : ∀ f g, i f = d g → ∃ t : ℂ, f = t • f₀)
    (j : Fin n) (x : PiLp 2 F) :
    blockForm c j x = 0 ↔
      ∃ v : ↥(⨅ k, Y k), ∀ s, x (clockPathWord q j s) =
        c.kernelVec f₀ g₀ j v (clockPathWord q j s) := by
  let a : ℂ := ((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  let ker := c.kernelVec f₀ g₀ j
  have coords (v : ↥(⨅ k, Y k)) :
      c.idle j (ker v (clockPathWord q j .idle)) = f₀ ⊗ₜ ((a • v : ↥(⨅ k, Y k)) : S) ∧
      (∀ y, c.sweep j y (ker v (clockPathWord q j (.sweep y))) =
        δ • (i f₀ ⊗ₜ ((a • v : ↥(⨅ k, Y k)) : S))) ∧
      c.done j (ker v (clockPathWord q j .done)) = δ • (g₀ ⊗ₜ ((a • v : ↥(⨅ k, Y k)) : S)) ∧
      ∀ k, (c.branch j k (ker v (clockPathWord q j (.branch (Fin.castLE hm k)))) : E ⊗[ℂ] S) =
        δ • (f₀ ⊗ₜ ((a • v : ↥(⨅ k, Y k)) : S)) := by
    simp only [ker, ClockPathChart.kernelVec_apply_idle, ClockPathChart.kernelVec_apply_sweep,
      ClockPathChart.kernelVec_apply_done, ClockPathChart.kernelVec_apply_branch, map_smul,
      LinearIsometryEquiv.apply_symm_apply, Submodule.coe_smul, TensorProduct.tmul_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul,
      LinearMap.lTensor_tmul, Submodule.coe_subtype, a]
    simp [mul_comm (δ : ℂ)]
  unfold blockForm
  rw [zero_coordinates c.antitone hδ hn f₀ g₀ hg₀ hmatch]
  constructor
  · rintro ⟨v, hf, hu, hg, hw⟩
    let v' := a⁻¹ • v
    have h : a • v' = v := smul_inv_smul₀ ha v
    obtain ⟨hf', hu', hg', hw'⟩ := coords v'
    simp only [h] at hf' hu' hg' hw'
    refine ⟨v', fun s ↦ ?_⟩
    cases s with
    | idle => exact (c.idle j).injective (hf.trans hf'.symm)
    | sweep y => exact (c.sweep j y).injective ((hu y).trans (hu' y).symm)
    | done => exact (c.done j).injective (hg.trans hg'.symm)
    | branch k =>
        by_cases hk : k.val < m
        · let l : Fin m := ⟨k.val, hk⟩
          exact (c.branch j l).injective (Subtype.ext ((hw l).trans (hw' l).symm))
        · rw [branch_zero_of_le c j k (by omega) (x _),
            c.kernelVec_apply_branch_of_le _ _ _ _ (by omega)]
  · rintro ⟨v, hv⟩
    refine ⟨a • v, ?_⟩
    obtain ⟨hf, hu, hg, hw⟩ := coords v
    exact ⟨by rw [hv, hf], fun y ↦ by rw [hv, hu], by rw [hv, hg], fun k ↦ by rw [hv, hw]⟩

private def blockNormSq (j : Fin n) (x : PiLp 2 F) : ℝ :=
  ‖x (clockPathWord q j .idle)‖ ^ 2 + ∑ y, ‖x (clockPathWord q j (.sweep y))‖ ^ 2 +
    ‖x (clockPathWord q j .done)‖ ^ 2 +
    ∑ k : Fin m, ‖x (clockPathWord q j (.branch (Fin.castLE hm k)))‖ ^ 2

omit [Fintype Q] [DecidableEq Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)]
  [FiniteDimensional ℂ S] in
private theorem block_eq_zero_of_idle_eq_zero (hδ : 0 < δ) (j : Fin n) (x : PiLp 2 F)
    (hx : blockForm c j x = 0) (hf : x (clockPathWord q j .idle) = 0) (s : ClockStep n) :
    x (clockPathWord q j s) = 0 := by
  let f := c.idle j (x (clockPathWord q j .idle))
  let u y := c.sweep j y (x (clockPathWord q j (.sweep y)))
  let g := c.done j (x (clockPathWord q j .done))
  let w k := c.branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k))))
  have hnorm := (ClockGap.norms_of_clockForm_eq_zero (i.rTensor S) (d.rTensor S) hδ f u g w hx).2
  have hf' : ‖f‖ = 0 := by simp [f, hf]
  rw [hf', mul_zero] at hnorm
  cases s with
  | idle => exact hf
  | sweep y =>
      exact norm_eq_zero.mp (by simpa only [u, LinearIsometryEquiv.norm_map] using hnorm.1 y)
  | done => exact norm_eq_zero.mp (by simpa only [g, LinearIsometryEquiv.norm_map] using hnorm.2.1)
  | branch k =>
      by_cases hk : k.val < m
      · let l : Fin m := ⟨k.val, hk⟩
        exact norm_eq_zero.mp (((c.branch j l).norm_map _).symm.trans (hnorm.2.2 l))
      · exact branch_zero_of_le c j k (by omega) _

omit [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem le_blockForm (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (hi : ∀ f g, ∃ f' g', i f' = d g' ∧ σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i f - d g‖ ^ 2)
    (f₀ : E) (g₀ : G) (hg₀ : d g₀ = i f₀) (hmatch : ∀ f g, i f = d g → ∃ t : ℂ, f = t • f₀)
    (j : Fin n) (x : PiLp 2 F) (hx : ∀ v, ⟪c.kernelVec f₀ g₀ j v, x⟫_ℂ = 0)
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ L] [FiniteDimensional ℂ G] :
    δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + m) ^ 2) * blockNormSq (q := q) (hm := hm) j x ≤
      blockForm c j x := by
  let f := c.idle j (x (clockPathWord q j .idle))
  let u y := c.sweep j y (x (clockPathWord q j (.sweep y)))
  let g := c.done j (x (clockPathWord q j .done))
  let w k := c.branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k))))
  have h := ClockGapSpin.le_clockForm_of_orthogonal i d hδ hδ' (by omega : 1 ≤ n - 1)
    Y c.antitone hσ hi f u g w (fun f' u' g' w' he ↦ by
      obtain ⟨v, rfl, hu, rfl, hw⟩ :=
        (zero_coordinates c.antitone hδ hn f₀ g₀ hg₀ hmatch f' u' g' w').mp he
      simp only [hu, hw, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal]
      have hh := hx v
      rw [inner_kernel_coordinates] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (by positivity) _).ne'))
  have hcast : ((↑(n - 1) : ℝ) + m + 1) = (n : ℝ) + m := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hcast] at h
  have hw (k : Fin m) : ‖w k‖ = ‖x (clockPathWord q j (.branch (Fin.castLE hm k)))‖ :=
    (c.branch j k).norm_map _
  simpa only [f, u, g, ← hw, LinearIsometryEquiv.norm_map, blockNormSq, blockForm] using h

end Chart

private def activeStep {m : ℕ} (hm : m ≤ n - 1) : Unit ⊕ Fin (n - 1) ⊕ Unit ⊕ Fin m → ClockStep n
  | .inl _ => .idle
  | .inr (.inl y) => .sweep y
  | .inr (.inr (.inl _)) => .done
  | .inr (.inr (.inr k)) => .branch (Fin.castLE hm k)

private theorem activeStep_injective {m : ℕ} (hm : m ≤ n - 1) :
    Function.Injective (activeStep hm) := by
  intro a b h
  rcases a with u | y | u | k <;> rcases b with v | y' | v | k' <;>
    simp_all [activeStep, Fin.ext_iff]

variable [∀ w, FiniteDimensional ℂ (F w)] [∀ e, FiniteDimensional ℂ (M e)]
  {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
  [∀ q, NormedAddCommGroup (M₀ q)] [∀ q, InnerProductSpace ℂ (M₀ q)]
  [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ (G₀ q)]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q} {j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q}
  {m : ℕ} {hm : m ≤ n - 1} {Y : Fin m → Submodule ℂ S}
  (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)

include c in
omit [DecidableEq Q] [∀ w, FiniteDimensional ℂ (F w)] [∀ e, FiniteDimensional ℂ (M e)]
  [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem norm_sq_legal (hn : 2 ≤ n) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → markCount w = 1 ∧ IsClockWord w) :
    ‖x‖ ^ 2 = ∑ j : Fin n, ∑ q : Q, blockNormSq (hm := hm) (q := q) j x := by
  classical
  let p (a : Fin n × Q × (Unit ⊕ Fin (n - 1) ⊕ Unit ⊕ Fin m)) :=
    clockPathWord a.2.1 a.1 (activeStep hm a.2.2)
  have hp : Function.Injective p := fun a b h ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := path_inj h
    exact Prod.ext h₁ (Prod.ext h₂ (activeStep_injective hm h₃))
  rw [PiLp.norm_sq_eq_of_L2, sum_on_image p hp, Fintype.sum_prod_type]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    simp only [p, Fintype.sum_sum_type, Fintype.sum_unique, activeStep, blockNormSq]
    abel
  · intro w hw
    have hne : x w ≠ 0 := fun h ↦ hw (by simp [h])
    obtain ⟨j, q, s, rfl⟩ := (isClockWord_iff_path hn (hx _ hne).1).mp (hx _ hne).2
    cases s with
    | idle => exact ⟨⟨j, q, .inl ()⟩, rfl⟩
    | sweep y => exact ⟨⟨j, q, .inr (.inl y)⟩, rfl⟩
    | done => exact ⟨⟨j, q, .inr (.inr (.inl ()))⟩, rfl⟩
    | branch k =>
        have hk : k.val < m := by
          by_contra! h
          exact hne (branch_zero_of_le (c q) j k h (x _))
        exact ⟨⟨j, q, .inr (.inr (.inr ⟨k.val, hk⟩))⟩, rfl⟩

omit [DecidableEq Q] [∀ w, FiniteDimensional ℂ (F w)] [∀ e, FiniteDimensional ℂ (M e)] in
private theorem selector_eq_zero_iff_form (x : PiLp 2 F) :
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

private def legalPart (x : PiLp 2 F) : PiLp 2 F := by
  classical
  exact WithLp.toLp 2 (fun w ↦ if IsClockWord w then x w else 0)

omit [DecidableEq Q] in
private theorem split_one_mark (hn : 2 ≤ n) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → markCount w = 1) :
    let b := legalPart x
    let d := x - b
    (∀ w, b w ≠ 0 → markCount w = 1 ∧ IsClockWord w) ∧
    ‖d‖ ^ 2 ≤ RCLike.re ⟪d, clockSelector δ α β d⟫_ℂ ∧
    ‖x‖ ^ 2 = ‖b‖ ^ 2 + ‖d‖ ^ 2 ∧
    RCLike.re ⟪x, clockSelector δ α β x⟫_ℂ =
      RCLike.re ⟪b, clockSelector δ α β b⟫_ℂ + RCLike.re ⟪d, clockSelector δ α β d⟫_ℂ := by
  classical
  dsimp only
  let b := legalPart x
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
  refine ⟨hb', le_clockSelector_of_illegal δ α β hn d hd', ?_, ?_⟩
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

/-- The orthonormal clock kernel and the one-mark selector gap. `module: selector-path.kernel` -/
theorem kernel_and_gap {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
    [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
    [∀ q, InnerProductSpace ℂ (M₀ q)]
    [∀ q, FiniteDimensional ℂ (M₀ q)] [∀ q, NormedAddCommGroup (G₀ q)]
    [∀ q, InnerProductSpace ℂ (G₀ q)]
    [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    (hn : 2 ≤ n) (hδ : 0 < δ) (hδ' : δ ≤ 1) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q)
    (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
    (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
    (σ : ℝ) (hσ : 0 < σ)
    (hi : ∀ q f g, ∃ f' g', i₀ q f' = j₀ q g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2)
    (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ z g₀ = i₀ z f₀)
    (hz : ∀ f g, i₀ z f = j₀ z g → ∃ a : ℂ, f = a • f₀)
    (hq : ∀ q, q ≠ z → ∀ f g, i₀ q f = j₀ q g → f = 0) :
    let Λ := min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + m) ^ 2))
    (∀ j j' v v', ⟪(c z).kernelVec f₀ g₀ j v, (c z).kernelVec f₀ g₀ j' v'⟫_ℂ =
        if j = j' then ⟪(v : S), (v' : S)⟫_ℂ else 0) ∧
    (∀ x : PiLp 2 F, (∀ w, x w ≠ 0 → markCount w = 1) →
      (clockSelector δ α β x = 0 ↔
        ∃ v : Fin n → ↥(⨅ k, Y k), x = ∑ j, (c z).kernelVec f₀ g₀ j (v j))) ∧
    (∀ x : PiLp 2 F, (∀ w, x w ≠ 0 → markCount w = 1) →
      (∀ j v, ⟪(c z).kernelVec f₀ g₀ j v, x⟫_ℂ = 0) →
        Λ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, clockSelector δ α β x⟫_ℂ) := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  let C := clockSelector δ α β
  let K := (c z).kernelVec f₀ g₀
  let γ := δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((↑(r + 2) : ℝ) + m) ^ 2)
  have hk (j : Fin (r + 2)) (v : ↥(⨅ k, Y k)) (w) (h : ∀ s, w ≠ clockPathWord z j s) :
      K j v w = 0 := (c z).kernelVec_apply_of_forall_ne f₀ g₀ j v h
  have hk' (j t : Fin (r + 2)) (v : ↥(⨅ k, Y k)) (q : Q) (s : ClockStep (r + 2))
      (h : t ≠ j ∨ q ≠ z) : K j v (clockPathWord q t s) = 0 := hk j v _ fun u he ↦ by
    obtain ⟨ht, hq, _⟩ := path_inj he
    exact h.elim (fun h ↦ h ht) (fun h ↦ h hq)
  have hK (v : Fin (r + 2) → ↥(⨅ k, Y k)) (t : Fin (r + 2)) (q : Q)
      (s : ClockStep (r + 2)) :
      (∑ j, K j (v j)) (clockPathWord q t s) =
        if q = z then K t (v t) (clockPathWord q t s) else 0 := by
    rw [PiLp.sum_apply, Finset.sum_eq_single t
      (fun j _ hj ↦ hk' j t _ q s (Or.inl (Ne.symm hj))) (by simp)]
    split_ifs with h
    · rfl
    · exact hk' t t _ q s (Or.inr h)
  have hspan (q : Q) (hq' : q ≠ z) (f : F₀ q) (g : G₀ q) (h : i₀ q f = j₀ q g) :
      ∃ a : ℂ, f = a • (0 : F₀ q) := ⟨0, by simpa using hq q hq' f g h⟩
  have hzero (q : Q) (j : Fin (r + 2)) (v : ↥(⨅ k, Y k)) :
      (c q).kernelVec 0 0 j v = 0 := by
    have hbranch (k : Fin m) : (⟨(0 : F₀ q ⊗[ℂ] S), Submodule.zero_mem _⟩ :
        ((Y k).subtype.lTensor (F₀ q)).range) = 0 := rfl
    have hb (k : Fin m) : ((c q).branch j k).symm 0 = 0 := ((c q).branch j k).symm.map_zero
    simp only [ClockPathChart.kernelVec, TensorProduct.zero_tmul, map_zero, hbranch, hb,
      (PiLp.single_eq_zero_iff 2 _).2 rfl, smul_zero, Finset.sum_const_zero, add_zero]
  have hform (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w = 1 ∧ IsClockWord w) :
      RCLike.re ⟪x, C x⟫_ℂ = ∑ j : Fin (r + 2), ∑ q, blockForm (c q) j x := by
    change RCLike.re ⟪x, clockSelector δ α β x⟫_ℂ = _
    rw [selector_legal_form α β x hx]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ blockForm_rows (c q) j x
  have hblocks (x : PiLp 2 F) :
      (∑ j : Fin (r + 2), ∑ q, blockForm (c q) j x) = 0 ↔
        ∀ j q, blockForm (c q) j x = 0 := by
    rw [← Fintype.sum_prod_type (fun p : Fin (r + 2) × Q ↦ blockForm (c p.2) p.1 x),
      Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ blockForm_nonneg (c p.2) p.1 x)]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro j t v w
    simpa only [eq_comm] using (c z).inner_kernelVec f₀ g₀ hf₀ hg₀ t j w v
  · intro x hx
    let b := legalPart x
    let d := x - b
    obtain ⟨hb, hd, _, hsplit⟩ := split_one_mark (δ := δ) (α := α) (β := β) hn x hx
    constructor
    · intro h
      have hh := (selector_eq_zero_iff_form (δ := δ) (α := α) (β := β) x).mp h
      rw [hsplit, hform b hb] at hh
      have hnonneg : 0 ≤ ∑ j : Fin (r + 2), ∑ q, blockForm (c q) j b :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun q _ ↦ blockForm_nonneg (c q) j b
      have hd0 : d = 0 := by
        have h : ‖d‖ ^ 2 ≤ 0 := by linarith
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg d])
      have hxb : x = b := sub_eq_zero.mp hd0
      have hZ := (hblocks b).mp (by linarith [sq_nonneg ‖d‖])
      choose v hv using fun j ↦ (blockForm_zero_iff (c z) hδ hn f₀ g₀ hg₀ hz j b).mp (hZ j z)
      refine ⟨v, ?_⟩
      rw [hxb]
      ext w
      by_cases hw : ∃ t q s, w = clockPathWord q t s
      · obtain ⟨t, q, s, rfl⟩ := hw
        rw [hK]
        split_ifs with he
        · subst q
          exact hv t s
        · obtain ⟨v', hv'⟩ :=
            (blockForm_zero_iff (c q) hδ hn 0 0 (by simp) (hspan q he) t b).mp (hZ t q)
          exact block_eq_zero_of_idle_eq_zero (c q) hδ t b (hZ t q)
            (by simpa [hzero] using hv' .idle) s
      · have hb0 : b w = 0 := by
          by_contra h
          exact hw ((isClockWord_iff_path hn (hb w h).1).mp (hb w h).2)
        rw [hb0, PiLp.sum_apply,
          Finset.sum_eq_zero fun j _ ↦ hk j _ w (fun s he ↦ hw ⟨j, z, s, he⟩)]
    · rintro ⟨v, rfl⟩
      have hsum (w) (hw : (∑ j, K j (v j)) w ≠ 0) : markCount w = 1 ∧ IsClockWord w := by
        by_cases he : ∃ j s, w = clockPathWord z j s
        · obtain ⟨j, s, rfl⟩ := he
          exact ⟨markCount_clockPathWord z j s,
            (isClockWord_iff_path hn (markCount_clockPathWord z j s)).mpr ⟨j, z, s, rfl⟩⟩
        · exfalso
          apply hw
          rw [PiLp.sum_apply, Finset.sum_eq_zero fun j _ ↦ hk j _ w (fun s hs ↦ he ⟨j, s, hs⟩)]
      apply (selector_eq_zero_iff_form (δ := δ) (α := α) (β := β) _).mpr
      rw [hform _ hsum, hblocks]
      intro t q
      by_cases he : q = z
      · subst q
        exact (blockForm_zero_iff (c z) hδ hn f₀ g₀ hg₀ hz t _).mpr
          ⟨v t, fun s ↦ by rw [hK, ite_eq_left rfl]⟩
      · apply (blockForm_zero_iff (c q) hδ hn 0 0 (by simp) (hspan q he) t _).mpr
        exact ⟨0, fun s ↦ by rw [hK, ite_eq_right he, hzero]; rfl⟩
  · intro x hx hxK
    let b := legalPart x
    let d := x - b
    obtain ⟨hb, hd, hnorm, hsplit⟩ := split_one_mark (δ := δ) (α := α) (β := β) hn x hx
    have hKb (j : Fin (r + 2)) (v : ↥(⨅ k, Y k)) : ⟪K j v, b⟫_ℂ = 0 := by
      have ho : ⟪K j v, d⟫_ℂ = 0 := PiLp.inner_eq_zero_of_disjoint fun w ↦ by
        by_cases he : ∃ s, w = clockPathWord z j s
        · obtain ⟨s, rfl⟩ := he
          have hl := (isClockWord_iff_path hn (markCount_clockPathWord z j s)).mpr ⟨j, z, s, rfl⟩
          exact Or.inr (by change x _ - b _ = 0; simp [b, legalPart, hl])
        · exact Or.inl (hk j v _ fun s hs ↦ he ⟨s, hs⟩)
      change ⟪K j v, x - b⟫_ℂ = 0 at ho
      rwa [inner_sub_right, hxK j v, zero_sub, neg_eq_zero] at ho
    have hg (j : Fin (r + 2)) (q : Q) :
        γ * blockNormSq (hm := hm) (q := q) j b ≤ blockForm (c q) j b := by
      by_cases he : q = z
      · subst q
        exact le_blockForm (c z) hδ hδ' hn hσ (hi z) f₀ g₀ hg₀ hz j b (hKb j)
      · exact le_blockForm (c q) hδ hδ' hn hσ (hi q) 0 0 (by simp) (hspan q he) j b
          (by simp [hzero])
    change min 1 γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, C x⟫_ℂ
    rw [hnorm, hsplit, hform b hb, mul_add]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_right (min_le_right 1 γ) (sq_nonneg ‖b‖)).trans ?_
      rw [norm_sq_legal c hn b hb]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun q _ ↦ hg j q
    · exact (mul_le_mul_of_nonneg_right (min_le_left 1 γ) (sq_nonneg ‖d‖)).trans (by simpa using hd)

end

end CftAnyons.Selector
