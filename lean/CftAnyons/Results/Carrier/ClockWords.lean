/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockPath
public import CftAnyons.ForMathlib.FinRotate

/-! # Classification and closure of the clock words with one mark -/

@[expose] public section

namespace CftAnyons.ClockWords

open ClockLetter

variable {Q : Type*} {n : ℕ}

private abbrev Position (n : ℕ) := {i : ℕ // 1 ≤ i ∧ i < n}

private abbrev Parameters (Q : Type*) (n : ℕ) :=
  (Q ⊕ (Q × Position n)) ⊕ (Q ⊕ (Q × Position n))

private def pathIndex (y : Position n) : Fin (n - 1) :=
  ⟨y.val - 1, by have := y.property; omega⟩

private theorem pathIndex_val (y : Position n) : (pathIndex y).val + 1 = y.val :=
  Nat.sub_add_cancel y.property.1

private def pathLabel : Parameters Q n → Q
  | .inl (.inl q) | .inl (.inr (q, _)) | .inr (.inl q) | .inr (.inr (q, _)) => q

private def pathStep : Parameters Q n → ClockStep n
  | .inl (.inl _) => .idle
  | .inl (.inr (_, y)) => .sweep (pathIndex y)
  | .inr (.inl _) => .done
  | .inr (.inr (_, k)) => .branch (pathIndex k)

local notation "atZero" => (fun p ↦ clockPathWord (pathLabel p) 0 (pathStep p))

private theorem next_val_of_lt {j : Fin n} (hj : j.val + 1 < n) :
    (finRotate n j).val = j.val + 1 := by
  rw [val_finRotate, Nat.mod_eq_of_lt hj]

private theorem next_val_of_last {j : Fin n} (hj : j.val + 1 = n) :
    (finRotate n j).val = 0 := by
  rw [val_finRotate, hj, Nat.mod_self]

private theorem adj_step {w : Fin n → ClockLetter Q n} (hw : IsClockWord w) {i j : Fin n}
    (hij : i.val + 1 = j.val) : (w i).Adj (w j) := by
  have he : finRotate n i = j := Fin.ext ((next_val_of_lt (hij ▸ j.isLt)).trans hij)
  simpa only [he] using hw i

private theorem adj_wrap {w : Fin n → ClockLetter Q n} (hw : IsClockWord w) {i j : Fin n}
    (hi : i.val + 1 = n) (hj : j.val = 0) : (w i).Adj (w j) := by
  have he : finRotate n i = j := Fin.ext ((next_val_of_last hi).trans hj.symm)
  simpa only [he] using hw i

section

variable [NeZero n]

private theorem family_mark (p : Parameters Q n) (j : Fin n) :
    (atZero p j).IsMark ↔ j.val = 0 := by
  rcases p with (q | ⟨q, y⟩) | (q | ⟨q, k⟩) <;>
    simp only [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val] <;>
      split <;> (try split) <;> (try split) <;> simp_all [IsMark]

private theorem family_legal (hn : 2 ≤ n) (p : Parameters Q n) : IsClockWord (atZero p) := by
  intro j
  let s := finRotate n j
  change Adj (atZero p j) (atZero p s)
  have hnext : s.val = j.val + 1 ∨ (s.val = 0 ∧ j.val + 1 = n) := by
    by_cases h : j.val + 1 < n
    · exact Or.inl (next_val_of_lt h)
    · have he : j.val + 1 = n := by omega
      exact Or.inr ⟨next_val_of_last he, he⟩
  rcases p with (q | ⟨q, y⟩) | (q | ⟨q, k⟩) <;>
    simp only [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val]
  all_goals
    rcases hnext with hnext | ⟨hs, hj⟩
    all_goals
      split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split)
      all_goals
        try first
        | omega
        | exact Adj.rr
        | exact Adj.ll _
        | exact Adj.lh _
        | exact Adj.hr _
        | exact Adj.b0r _
        | exact Adj.al _
        | exact Adj.ah _
        | exact Adj.b1l _
        | exact Adj.rb0 _
        | exact Adj.ra _
        | exact Adj.ha _
        | exact Adj.lb1 _
        | exact Adj.rp _
  all_goals
    have hk₁ := k.property.1
    have hk₂ := k.property.2
    first
    | omega
    | convert Adj.pd q (by omega : 3 ≤ n) using 1 <;> congr <;> omega
    | convert Adj.pg q hn using 1 <;> congr <;> omega
    | have hs : s.val = j.val + 1 := by omega
      convert Adj.dd (n := n) q (i := j.val) (by omega) (by omega) using 1
      congr
    | convert Adj.dg (n := n) q (i := j.val) (by omega) (by omega) using 1 <;> congr <;> omega
    | exact Adj.gr q (i := k.val) k.property.1 (by omega)
    | exact Adj.gp q (i := k.val) k.property.1 (by omega)

private theorem classify_b0 (hn : 2 ≤ n) {w : Fin n → ClockLetter Q n} (hw : IsClockWord w)
    (hu : ∀ j, (w j).IsMark ↔ j.val = 0) {q : Q} (h0 : w ⟨0, by omega⟩ = .B0 q) :
    w = atZero (.inl (.inl q)) := by
  funext j
  induction j using Fin.strong_induction_on with
  | h j ih =>
    by_cases hj : j.val = 0
    · simpa [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, hj,
      show j = ⟨0, by omega⟩ from Fin.ext hj] using h0
    · have hnot : ¬ (w j).IsMark := fun h ↦ hj ((hu j).mp h)
      let i : Fin n := ⟨j.val - 1, by omega⟩
      have ha := adj_step hw (i := i) (j := j) (by dsimp [i]; omega)
      rw [ih i (by change i.val < j.val; dsimp [i]; omega)] at ha
      simp only [pathLabel, pathStep, clockPathWord, sub_zero, ite_eq_right hj]
      simp only [pathLabel, pathStep, clockPathWord, sub_zero] at ha
      generalize w j = b at ha hnot ⊢
      split at ha <;> cases ha <;> simp_all [IsMark]

private theorem classify_b1 (hn : 2 ≤ n) {w : Fin n → ClockLetter Q n} (hw : IsClockWord w)
    (hu : ∀ j, (w j).IsMark ↔ j.val = 0) {q : Q} (h0 : w ⟨0, by omega⟩ = .B1 q) :
    w = atZero (.inr (.inl q)) := by
  have go (d : ℕ) : ∀ (j : Fin n), j.val ≠ 0 → j.val + d + 1 = n → w j = .L q := by
    induction d with
    | zero =>
      intro j _ hj
      have ha := adj_wrap hw (i := j) (j := ⟨0, by omega⟩) (by omega) rfl
      rw [h0] at ha
      generalize w j = a at ha ⊢
      cases ha
      rfl
    | succ d ih =>
      intro j hj hd
      let i : Fin n := ⟨j.val + 1, by omega⟩
      have ha := adj_step hw (i := j) (j := i) rfl
      rw [ih i (by dsimp [i]; omega) (by dsimp [i]; omega)] at ha
      have hnot : ¬ (w j).IsMark := fun h ↦ hj ((hu j).mp h)
      generalize w j = a at ha hnot ⊢
      cases ha <;> simp_all [IsMark]
  funext j
  by_cases hj : j.val = 0
  · simpa [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, hj,
    show j = ⟨0, by omega⟩ from Fin.ext hj] using h0
  · simpa only [pathLabel, pathStep, clockPathWord, sub_zero, ite_eq_right hj] using
      go (n - (j.val + 1)) j hj (by omega)

private theorem classify_a (hn : 2 ≤ n) {w : Fin n → ClockLetter Q n} (hw : IsClockWord w)
    (hu : ∀ j, (w j).IsMark ↔ j.val = 0) {q : Q} (h0 : w ⟨0, by omega⟩ = .A q) :
    ∃ y, w = atZero (.inl (.inr (q, y))) := by
  have walk (j : Fin n) :
      (∀ i : Fin n, 0 < i.val → i.val ≤ j.val → w i = .L q) ∨
      ∃ y : Position n, y.val ≤ j.val ∧
        ∀ i : Fin n, i.val ≤ j.val → w i = atZero (.inl (.inr (q, y))) i := by
    induction j using Fin.strong_induction_on with
    | h j ih =>
      by_cases hj : j.val = 0
      · exact Or.inl (fun i hi hij ↦ by omega)
      let i : Fin n := ⟨j.val - 1, by omega⟩
      have hij : i.val + 1 = j.val := by dsimp [i]; omega
      have ha := adj_step hw hij
      have hnot : ¬ (w j).IsMark := fun h ↦ hj ((hu j).mp h)
      rcases ih i (by change i.val < j.val; omega) with hL | ⟨y, hy, hw'⟩
      · have step : w j = .L q ∨ w j = .H q := by
          generalize w j = b at ha hnot ⊢
          by_cases hi : i.val = 0
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, h0] at ha
            cases ha <;> simp
          · rw [hL i (by omega) le_rfl] at ha
            cases ha <;> simp_all [IsMark]
        rcases step with hL' | hH
        · exact Or.inl (fun t ht htj ↦ if he : t = j then he ▸ hL' else
            hL t ht (by have := fun h ↦ he (Fin.ext h); omega))
        · refine Or.inr ⟨⟨j.val, by omega, j.isLt⟩, le_rfl, fun t htj ↦ ?_⟩
          by_cases ht : t.val = 0
          · simpa [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, ht,
            show t = ⟨0, by omega⟩ from Fin.ext ht] using h0
          by_cases he : t.val = j.val
          · simpa [Fin.ext he, pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val,
              hj] using hH
          · simpa [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, ht,
            show t.val < j.val by omega] using hL t (by omega) (by omega)
      · refine Or.inr ⟨y, by omega, fun t htj ↦ ?_⟩
        by_cases ht : t.val ≤ i.val
        · exact hw' t ht
        have hti : t = j := Fin.ext (by omega)
        subst t
        have hi : i.val ≠ 0 := by have := y.property.1; omega
        rw [hw' i le_rfl] at ha
        simp only [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, ite_eq_right hi,
          ite_eq_right (not_lt.mpr hy)] at ha
        simp only [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, ite_eq_right hj,
          ite_eq_right (show ¬ j.val < y.val by omega),
          ite_eq_right (show j.val ≠ y.val by omega)]
        generalize w j = b at ha hnot ⊢
        split at ha <;> cases ha <;> simp_all [IsMark]
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast : last.val + 1 = n := by dsimp [last]; omega
  rcases walk last with hL | ⟨y, _, hy⟩
  · have ha := adj_wrap hw hlast (j := ⟨0, by omega⟩) rfl
    rw [h0, hL last (by omega) le_rfl] at ha
    cases ha
  · exact ⟨y, funext fun j ↦ hy j (by omega)⟩

private theorem classify_p (hn : 2 ≤ n) {w : Fin n → ClockLetter Q n} (hw : IsClockWord w)
    (hu : ∀ j, (w j).IsMark ↔ j.val = 0) {q : Q} (h0 : w ⟨0, by omega⟩ = .P q) :
    ∃ k, w = atZero (.inr (.inr (q, k))) := by
  have walk (j : Fin n) :
      (∀ i : Fin n, 0 < i.val → i.val ≤ j.val →
        ∃ hi hn, w i = .D q i.val hi hn) ∨
      ∃ k : Position n, k.val ≤ j.val ∧
        ∀ i : Fin n, i.val ≤ j.val → w i = atZero (.inr (.inr (q, k))) i := by
    induction j using Fin.strong_induction_on with
    | h j ih =>
      by_cases hj : j.val = 0
      · exact Or.inl (fun i hi hij ↦ by omega)
      let i : Fin n := ⟨j.val - 1, by omega⟩
      have hij : i.val + 1 = j.val := by dsimp [i]; omega
      have ha := adj_step hw hij
      have hnot : ¬ (w j).IsMark := fun h ↦ hj ((hu j).mp h)
      rcases ih i (by change i.val < j.val; omega) with hD | ⟨k, hk, hw'⟩
      · have step : (∃ h₁ h₂, w j = .D q j.val h₁ h₂) ∨
            w j = .G q j.val (by omega) (by omega) := by
          generalize w j = b at ha ⊢
          by_cases hi : i.val = 0
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, h0] at ha
            have he : j.val = 1 := by omega
            cases ha with
            | pd _ hd => exact Or.inl ⟨by omega, by omega, by simp only [he]⟩
            | pg => exact Or.inr (by simp only [he])
          · obtain ⟨_, _, hd⟩ := hD i (by omega) le_rfl
            rw [hd] at ha
            cases ha with
            | dd _ _ hd => exact Or.inl ⟨by omega, by omega, by simp only [← hij]⟩
            | dg => exact Or.inr (by simp only [← hij])
        rcases step with hd | hg
        · exact Or.inl (fun t ht htj ↦ if he : t = j then he ▸ hd else
            hD t ht (by have := fun h ↦ he (Fin.ext h); omega))
        · refine Or.inr ⟨⟨j.val, by omega, j.isLt⟩, le_rfl, fun t htj ↦ ?_⟩
          by_cases ht : t.val = 0
          · simpa [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, ht,
            show t = ⟨0, by omega⟩ from Fin.ext ht] using h0
          by_cases he : t.val = j.val
          · simpa [Fin.ext he, pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val,
              hj] using hg
          · obtain ⟨_, _, hd⟩ := hD t (by omega) (by omega)
            simpa [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, ht,
              show t.val < j.val by omega] using hd
      · refine Or.inr ⟨k, by omega, fun t htj ↦ ?_⟩
        by_cases ht : t.val ≤ i.val
        · exact hw' t ht
        have hti : t = j := Fin.ext (by omega)
        subst t
        have hi : i.val ≠ 0 := by have := k.property.1; omega
        have hkj : k.val < j.val := by omega
        rw [hw' i le_rfl] at ha
        simp only [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val,
          dite_eq_right hi, dite_eq_right (not_lt.mpr hk)] at ha
        simp only [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val,
          dite_eq_right hj, dite_eq_right (not_lt.mpr hkj.le),
          ite_eq_right hkj.ne']
        generalize w j = b at ha hnot ⊢
        split at ha
        · cases ha with
          | gr => rfl
          | gp _ _ he => omega
        · cases ha <;> simp_all [IsMark]
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast : last.val + 1 = n := by dsimp [last]; omega
  rcases walk last with hD | ⟨k, _, hk⟩
  · obtain ⟨_, hd, _⟩ := hD last (by omega) le_rfl
    omega
  · exact ⟨k, funext fun j ↦ hk j (by omega)⟩

private theorem classify_family (hn : 2 ≤ n) {w : Fin n → ClockLetter Q n} (hw : IsClockWord w)
    (hu : ∀ j, (w j).IsMark ↔ j.val = 0) : ∃ p, w = atZero p := by
  let z : Fin n := ⟨0, by omega⟩
  have hm := (hu z).mpr rfl
  change (w z).IsMark at hm
  generalize he : w z = a at hm
  cases a <;> simp only [IsMark] at hm
  · exact ⟨.inl (.inl _), classify_b0 hn hw hu he⟩
  · obtain ⟨y, rfl⟩ := classify_a hn hw hu he
    exact ⟨.inl (.inr (_, y)), rfl⟩
  · exact ⟨.inr (.inl _), classify_b1 hn hw hu he⟩
  · obtain ⟨k, rfl⟩ := classify_p hn hw hu he
    exact ⟨.inr (.inr (_, k)), rfl⟩

private theorem family_b0 {p : Parameters Q n} {j : Fin n} {q : Q}
    (h : atZero p j = .B0 q) : p = .inl (.inl q) ∧ j.val = 0 := by
  have hz : j.val = 0 := (family_mark p j).mp (h ▸ trivial)
  rcases p with (r | ⟨r, y⟩) | (r | ⟨r, k⟩) <;> simp_all [pathLabel, pathStep, clockPathWord]

private theorem family_b1 {p : Parameters Q n} {j : Fin n} {q : Q}
    (h : atZero p j = .B1 q) : p = .inr (.inl q) ∧ j.val = 0 := by
  have hz : j.val = 0 := (family_mark p j).mp (h ▸ trivial)
  rcases p with (r | ⟨r, y⟩) | (r | ⟨r, k⟩) <;> simp_all [pathLabel, pathStep, clockPathWord]

private theorem family_h {p : Parameters Q n} {j : Fin n} {q : Q}
    (h : atZero p j = .H q) :
    ∃ hj, p = .inl (.inr (q, ⟨j.val, hj, j.isLt⟩)) := by
  rcases p with (r | ⟨r, y⟩) | (r | ⟨r, k⟩) <;>
    simp only [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val] at h <;>
    split at h <;> (try split at h) <;> (try split at h) <;> simp only [reduceCtorEq, H.injEq] at h
  subst r
  refine ⟨by omega, ?_⟩
  simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and]
  exact Subtype.ext (show y.val = j.val by omega)

private theorem family_g {p : Parameters Q n} {j : Fin n} {q : Q} {i : ℕ} {hi hn}
    (h : atZero p j = .G q i hi hn) :
    p = .inr (.inr (q, ⟨i, hi, by omega⟩)) ∧ j.val = i := by
  rcases p with (r | ⟨r, y⟩) | (r | ⟨r, k⟩) <;>
    simp only [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val] at h <;>
    split at h <;> (try split at h) <;> (try split at h) <;> simp only [reduceCtorEq, G.injEq] at h
  obtain ⟨rfl, hk⟩ := h
  refine ⟨?_, by omega⟩
  simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]
  exact Subtype.ext hk

private theorem family_injective (hn : 2 ≤ n) :
    Function.Injective (atZero : Parameters Q n → _) := by
  intro p p' h
  let z : Fin n := ⟨0, by omega⟩
  have hzero := congrFun h z
  rcases p with (q | ⟨q, y⟩) | (q | ⟨q, k⟩) <;>
    rcases p' with (r | ⟨r, y'⟩) | (r | ⟨r, k'⟩) <;>
      simp only [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, z, ite_true,
        dite_true, B0.injEq, A.injEq, B1.injEq, P.injEq,
        reduceCtorEq] at hzero
  all_goals subst r
  · rfl
  · let j : Fin n := ⟨y.val, y.property.2⟩
    have hy := y.property.1
    have hj : atZero (.inl (.inr (q, y))) j = .H q := by
      simp [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, j, show y.val ≠ 0 by omega]
    rw [h] at hj
    obtain ⟨_, he⟩ := family_h hj
    exact he.symm
  · rfl
  · let j : Fin n := ⟨k.val, k.property.2⟩
    have hk := k.property.1
    have hj : atZero (.inr (.inr (q, k))) j = .G q k.val hk (by omega) := by
      simp [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, j, show k.val ≠ 0 by omega]
    rw [h] at hj
    exact (family_g hj).1.symm

end

/-- With the only mark at zero, a word is legal exactly when it is one of the four displayed
families, indexed in order by the four summands. An `A q` word has a unique `H q` site, and the
family parameter determines the word injectively. `module: clock-words.classify` -/
theorem classify (hn : 2 ≤ n) (w : Fin n → ClockLetter Q n)
    (hz : (w ⟨0, by omega⟩).IsMark) (ho : ∀ j, j.val ≠ 0 → ¬ (w j).IsMark) :
    let word (p : (Q ⊕ (Q × {i : ℕ // 1 ≤ i ∧ i < n})) ⊕
        (Q ⊕ (Q × {i : ℕ // 1 ≤ i ∧ i < n}))) (j : Fin n) : ClockLetter Q n :=
      match p with
      | .inl (.inl q) => if j.val = 0 then .B0 q else .R
      | .inl (.inr (q, y)) =>
          if j.val = 0 then .A q
          else if j.val < y.val then .L q else if j.val = y.val then .H q else .R
      | .inr (.inl q) => if j.val = 0 then .B1 q else .L q
      | .inr (.inr (q, k)) =>
          if hz : j.val = 0 then .P q
          else if hl : j.val < k.val then .D q j.val (by omega) (by omega)
          else if j.val = k.val then .G q k.val k.property.1 (by omega) else .R
    (IsClockWord w ↔ ∃ p, w = word p) ∧
      (IsClockWord w → ∀ q, w ⟨0, by omega⟩ = .A q → ∃! j, w j = .H q) ∧
      Function.Injective word := by
  let : NeZero n := ⟨by omega⟩
  intro word
  have he : word = atZero := by
    funext p j
    rcases p with (q | ⟨q, y⟩) | (q | ⟨q, k⟩) <;>
      simp only [word, pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val]
  rw [he]
  have hu (j : Fin n) : (w j).IsMark ↔ j.val = 0 := by
    refine ⟨fun hm ↦ by_contra fun he ↦ ho j he hm, fun he ↦ ?_⟩
    rwa [show j = ⟨0, by omega⟩ from Fin.ext he]
  refine ⟨⟨fun hw ↦ classify_family hn hw hu, ?_⟩, ?_, family_injective hn⟩
  · rintro ⟨p, rfl⟩
    exact family_legal hn p
  · intro hw q hq
    obtain ⟨y, rfl⟩ := classify_a hn hw hu hq
    have hy := y.property.1
    refine ⟨⟨y.val, y.property.2⟩, ?_, fun j hj ↦ ?_⟩
    · simp [pathLabel, pathStep, clockPathWord, sub_zero, pathIndex_val, show y.val ≠ 0 by omega]
    · obtain ⟨_, he⟩ := family_h hj
      exact Fin.ext ((congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj he))).2).symm)

variable [NeZero n] in
private theorem family_moves (hn : 2 ≤ n) (p : Parameters Q n) (j : Fin n)
    (ab : ClockLetter Q n × ClockLetter Q n)
    (hm : Move (atZero p j, atZero p (finRotate n j)) ab ∨
      Move ab (atZero p j, atZero p (finRotate n j))) :
    ∃ p', Function.update (Function.update (atZero p) j ab.1) (finRotate n j) ab.2 = atZero p' := by
  let s := finRotate n j
  change Move (atZero p j, atZero p s) ab ∨ Move ab (atZero p j, atZero p s) at hm
  have step : s.val = j.val + 1 ∨ (s.val = 0 ∧ j.val + 1 = n) := by
    by_cases h : j.val + 1 < n
    · exact Or.inl (next_val_of_lt h)
    · have he : j.val + 1 = n := by omega
      exact Or.inr ⟨next_val_of_last he, he⟩
  have mark (t : Fin n) : (atZero p t).IsMark ↔ t.val = 0 := family_mark p t
  generalize he : (atZero p j, atZero p s) = cd at hm
  rcases hm with hm | hm <;> cases hm
  case' inl.b0r_ah q =>
    obtain ⟨rfl, hj⟩ := family_b0 (congrArg Prod.fst he)
    refine ⟨.inl (.inr (q, ⟨1, by omega, by omega⟩)), ?_⟩
  case' inl.hr_lh q =>
    have hs : s.val ≠ 0 := fun h ↦ by
      have hh := (mark s).mpr h
      rw [Prod.mk.inj he |>.2] at hh
      exact hh
    obtain ⟨_, rfl⟩ := family_h (congrArg Prod.fst he)
    refine ⟨.inl (.inr (q, ⟨s.val, by omega, s.isLt⟩)), ?_⟩
  case' inl.lb1_ha q =>
    obtain ⟨rfl, hs⟩ := family_b1 (congrArg Prod.snd he)
    refine ⟨.inl (.inr (q, ⟨j.val, by omega, j.isLt⟩)), ?_⟩
  case' inl.b0r_pg q h =>
    obtain ⟨rfl, hj⟩ := family_b0 (congrArg Prod.fst he)
    refine ⟨.inr (.inr (q, ⟨1, by omega, by omega⟩)), ?_⟩
  case' inl.gr_dg q i hi h =>
    obtain ⟨rfl, hj⟩ := family_g (congrArg Prod.fst he)
    refine ⟨.inr (.inr (q, ⟨s.val, by omega, s.isLt⟩)), ?_⟩
  case' inr.b0r_ah q =>
    have hj := (mark j).mp (show (atZero p j).IsMark from by rw [(Prod.mk.inj he).1]; trivial)
    obtain ⟨_, rfl⟩ := family_h (congrArg Prod.snd he)
    refine ⟨.inl (.inl q), ?_⟩
  case' inr.hr_lh q =>
    have hj : j.val ≠ 0 := fun h ↦ by
      have hh := (mark j).mpr h
      rw [Prod.mk.inj he |>.1] at hh
      exact hh
    obtain ⟨_, rfl⟩ := family_h (congrArg Prod.snd he)
    refine ⟨.inl (.inr (q, ⟨j.val, by omega, j.isLt⟩)), ?_⟩
  case' inr.lb1_ha q =>
    have hs := (mark s).mp (show (atZero p s).IsMark from by rw [(Prod.mk.inj he).2]; trivial)
    obtain ⟨_, rfl⟩ := family_h (congrArg Prod.fst he)
    refine ⟨.inr (.inl q), ?_⟩
  case' inr.b0r_pg q h =>
    have hj := (mark j).mp (show (atZero p j).IsMark from by rw [(Prod.mk.inj he).1]; trivial)
    obtain ⟨rfl, hs⟩ := family_g (congrArg Prod.snd he)
    refine ⟨.inl (.inl q), ?_⟩
  case' inr.gr_dg q i hi h =>
    have hj : j.val ≠ 0 := fun hz ↦ by
      have hh := (mark j).mpr hz
      rw [Prod.mk.inj he |>.1] at hh
      exact hh
    obtain ⟨rfl, hs⟩ := family_g (congrArg Prod.snd he)
    refine ⟨.inr (.inr (q, ⟨j.val, by omega, j.isLt⟩)), ?_⟩
  all_goals
    clear he mark
    funext t
    change Function.update (Function.update _ j _) s _ t = _
    simp only [Function.update_apply, Fin.ext_iff, pathLabel, pathStep, clockPathWord, sub_zero,
      pathIndex_val]
    dsimp only [s] at *
    repeat' first | rfl | omega | split
    all_goals (congr; omega)

/-- Either direction of a clock move preserves legality and the location of the sole mark,
including for a pair that wraps around the ring. `module: clock-words.moves` -/
theorem moves (hn : 2 ≤ n) (w : Fin n → ClockLetter Q n) (hw : IsClockWord w)
    (m : Fin n) (hu : ∀ i, (w i).IsMark ↔ i = m) (j : Fin n)
    (a b : ClockLetter Q n)
    (hm : Move (w j, w (finRotate n j)) (a, b) ∨ Move (a, b) (w j, w (finRotate n j))) :
    let w' := Function.update (Function.update w j a) (finRotate n j) b
    IsClockWord w' ∧ ∀ i, (w' i).IsMark ↔ i = m := by
  let : NeZero n := m.neZero
  let rotate (i : Fin n) := i + m
  have hcomm (i : Fin n) : rotate (finRotate n i) = finRotate n (rotate i) := by
    simp [rotate, add_right_comm]
  have hinj : Function.Injective rotate := fun _ _ h ↦ add_right_cancel h
  have hr (i : Fin n) : rotate (i - m) = i := sub_add_cancel i m
  let v := w ∘ rotate
  have hv : IsClockWord v := fun i ↦ by
    simpa only [v, Function.comp_apply, hcomm] using hw (rotate i)
  have hvm (i : Fin n) : (v i).IsMark ↔ i.val = 0 := by
    rw [show v i = w (rotate i) from rfl, hu, ← show rotate 0 = m by simp [rotate]]
    exact ⟨fun h ↦ congrArg Fin.val (hinj h), fun h ↦ congrArg rotate (Fin.ext h)⟩
  obtain ⟨p, hp⟩ := classify_family hn hv hvm
  let j' := j - m
  have hjr : rotate j' = j := hr j
  have hjs : rotate (finRotate n j') = finRotate n j := by rw [hcomm, hr]
  have hm' : Move (atZero p j', atZero p (finRotate n j')) (a, b) ∨
      Move (a, b) (atZero p j', atZero p (finRotate n j')) := by
    simpa only [← hp, v, Function.comp_apply, hjr, hjs] using hm
  obtain ⟨p', hp'⟩ := family_moves hn p j' (a, b) hm'
  dsimp only at hp' ⊢
  let w' := Function.update (Function.update w j a) (finRotate n j) b
  have hw' : w' ∘ rotate = atZero p' := by
    change Function.update (Function.update w j a) (finRotate n j) b ∘ rotate = _
    rw [← hjs, Function.update_comp_eq_of_injective _ hinj, ← hjr,
      Function.update_comp_eq_of_injective _ hinj]
    change Function.update (Function.update v j' a) (finRotate n j') b = _
    rw [hp]
    exact hp'
  have eval (i : Fin n) : w' (rotate i) = atZero p' i := congrFun hw' i
  change IsClockWord w' ∧ ∀ i, (w' i).IsMark ↔ i = m
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h := family_legal hn p' (i - m)
    simpa only [← eval, hcomm, hr] using h
  · have hm0 : rotate 0 = m := by simp [rotate]
    calc
      (w' i).IsMark ↔ (atZero p' (i - m)).IsMark := by rw [← eval, hr]
      _ ↔ (i - m).val = 0 := family_mark _ _
      _ ↔ i = m := ⟨fun h ↦ (hr i).symm.trans ((congrArg rotate (Fin.ext h)).trans hm0),
        fun h ↦ congrArg Fin.val (hinj ((hr i).trans (h.trans hm0.symm)))⟩

end CftAnyons.ClockWords
