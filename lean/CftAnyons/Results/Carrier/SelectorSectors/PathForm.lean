/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockForm
public import CftAnyons.Defs.ClockKernelVector
public import CftAnyons.Results.Carrier.ClockWords

/-!
# The clock selector on the path words

The legal words with one mark are the path words. On vectors supported on them the form of the
clock selector is the sum of the clock forms of the blocks `(q, j)` of a family of path charts, and
the squared norm is the sum over the entries of these blocks. The modules `selector-path` and
`kernel-multiplicity-bound` both rest on this.

This is a part of `module: selector-sectors`.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace BigOperators
open ContinuousLinearMap

namespace CftAnyons.Selector

noncomputable section

variable {Q : Type*} {n : ℕ}

private theorem rotate_add [NeZero n] (j t : Fin n) :
    finRotate n (j + t) = j + finRotate n t := by
  simp [finRotate_apply, add_assoc]

/-- A word with one mark is a clock word exactly when it is a path word. `db: clock-path-word` -/
theorem isClockWord_iff_path (hn : 2 ≤ n) {w : Fin n → ClockLetter Q n}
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

/-- A path word determines its site, its candidate and its step. `db: clock-path-word` -/
theorem path_inj {q q' : Q} {j j' : Fin n} {s s' : ClockStep n}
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

include c in
omit [Fintype Q] [DecidableEq Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
/-- The spaces of the branch words beyond the length of the branch are zero.
`db: clock-path-chart` -/
theorem branch_zero_of_le (j : Fin n) (k : Fin (n - 1)) (hk : m ≤ k.val)
    (x : F (clockPathWord q j (.branch k))) : x = 0 := by
  rcases c.length with h | h
  · exact (c.absent j k h).elim _ _
  · have := k.isLt
    omega

omit [Fintype Q] [DecidableEq Q] in
private theorem blockForm_rows {r : ℕ} {F : (Fin (r + 2) → ClockLetter Q (r + 2)) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q (r + 2) → Type*} [∀ e, NormedAddCommGroup (M e)]
    [∀ e, InnerProductSpace ℂ (M e)] [∀ e, CompleteSpace (M e)]
    {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e}
    {hm : m ≤ r + 2 - 1} (c : ClockPathChart δ α β q E L G S i d m hm Y)
    (j : Fin (r + 2)) (x : PiLp 2 F) :
    ∑ a : EdgeStep r, ‖moveRow δ α β (pathEdge j q a) x‖ ^ 2 =
      clockForm (i.rTensor S) (d.rTensor S) δ
        (c.idle j (x (clockPathWord q j .idle)))
        (fun y ↦ c.sweep j y (x (clockPathWord q j (.sweep y))))
        (c.done j (x (clockPathWord q j .done)))
        (fun k ↦ (c.branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k)))) :
          E ⊗[ℂ] S)) := by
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
    rw [c.row_absent j _ rfl _ (pathEdge_tgt j q e), clockForm_succ_zero]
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
    simp only [h₅, clockForm_succ_succ]
    ac_rfl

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

variable {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
  [∀ q, NormedAddCommGroup (M₀ q)] [∀ q, InnerProductSpace ℂ (M₀ q)]
  [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ (G₀ q)]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q} {j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q}
  {m : ℕ} {hm : m ≤ n - 1} {Y : Fin m → Submodule ℂ S}
  (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)

omit [DecidableEq Q] [∀ w, CompleteSpace (F w)] in
/-- A vector with prescribed components on the path words of one candidate at one site, and zero at
all other words. -/
theorem exists_blockVector (hm : m ≤ n - 1) (q : Q) (j : Fin n) (f : F (clockPathWord q j .idle))
    (u : ∀ y, F (clockPathWord q j (.sweep y))) (g : F (clockPathWord q j .done))
    (b : ∀ k : Fin m, F (clockPathWord q j (.branch (Fin.castLE hm k)))) :
    ∃ y : PiLp 2 F, (y (clockPathWord q j .idle) = f ∧
        (∀ t, y (clockPathWord q j (.sweep t)) = u t) ∧ y (clockPathWord q j .done) = g ∧
        ∀ k, y (clockPathWord q j (.branch (Fin.castLE hm k))) = b k) ∧
      (∀ w, (∀ s, w ≠ clockPathWord q j s) → y w = 0) ∧
      ∀ x : PiLp 2 F, ⟪y, x⟫_ℂ = ⟪f, x (clockPathWord q j .idle)⟫_ℂ +
        ∑ t, ⟪u t, x (clockPathWord q j (.sweep t))⟫_ℂ + ⟪g, x (clockPathWord q j .done)⟫_ℂ +
        ∑ k, ⟪b k, x (clockPathWord q j (.branch (Fin.castLE hm k)))⟫_ℂ := by
  classical
  let v : ∀ a, F (clockPathWord q j (activeStep hm a)) := fun a ↦ match a with
    | .inl _ => f
    | .inr (.inl t) => u t
    | .inr (.inr (.inl _)) => g
    | .inr (.inr (.inr k)) => b k
  let y : PiLp 2 F := ∑ a, PiLp.single 2 (clockPathWord q j (activeStep hm a)) (v a)
  have hy (a) : y (clockPathWord q j (activeStep hm a)) = v a := by
    rw [PiLp.sum_apply, Finset.sum_eq_single a _ (by simp), PiLp.single_eq_same]
    exact fun a' _ ha ↦ PiLp.single_eq_of_ne _
      (fun h ↦ ha (activeStep_injective hm (path_inj h).2.2).symm) _
  refine ⟨y, ⟨hy (.inl ()), fun t ↦ hy (.inr (.inl t)), hy (.inr (.inr (.inl ()))),
    fun k ↦ hy (.inr (.inr (.inr k)))⟩, fun w hw ↦ ?_, fun x ↦ ?_⟩
  · rw [PiLp.sum_apply]
    exact Finset.sum_eq_zero fun a _ ↦ PiLp.single_eq_of_ne _ (hw _) _
  · rw [sum_inner]
    simp only [PiLp.inner_single_left, Fintype.sum_sum_type, Fintype.sum_unique, activeStep, v]
    ring

include c in
omit [DecidableEq Q] in
/-- On legal words with one mark the form of the clock selector is the sum of the clock forms of
the blocks. -/
theorem re_inner_clockSelector_of_legal (hn : 2 ≤ n) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → markCount w = 1 ∧ IsClockWord w) :
    RCLike.re ⟪x, clockSelector δ α β x⟫_ℂ = ∑ j : Fin n, ∑ q : Q,
      clockForm ((i₀ q).rTensor S) ((j₀ q).rTensor S) δ
        ((c q).idle j (x (clockPathWord q j .idle)))
        (fun y ↦ (c q).sweep j y (x (clockPathWord q j (.sweep y))))
        ((c q).done j (x (clockPathWord q j .done)))
        (fun k ↦ ((c q).branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k)))) :
          F₀ q ⊗[ℂ] S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  rw [selector_legal_form α β x hx]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ blockForm_rows (c q) j x

include c in
omit [DecidableEq Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
/-- On legal words with one mark the squared norm is the sum over the entries of the blocks. -/
theorem norm_sq_legal (hn : 2 ≤ n) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → markCount w = 1 ∧ IsClockWord w) :
    ‖x‖ ^ 2 = ∑ j : Fin n, ∑ q : Q, (‖x (clockPathWord q j .idle)‖ ^ 2 +
      ∑ y, ‖x (clockPathWord q j (.sweep y))‖ ^ 2 + ‖x (clockPathWord q j .done)‖ ^ 2 +
      ∑ k : Fin m, ‖x (clockPathWord q j (.branch (Fin.castLE hm k)))‖ ^ 2) := by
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
    simp only [p, Fintype.sum_sum_type, Fintype.sum_unique, activeStep]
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

end

end CftAnyons.Selector
