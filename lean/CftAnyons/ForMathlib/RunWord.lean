/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FinRotatePow
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Words on a cycle cut along a run

A run of `r` positions from `j` in `ZMod m` splits a word on the cycle into the word on the run and
the word on the other positions, both read from `j` on. The run may pass `0`, and it may be empty or
the whole cycle. -/

@[expose] public section

namespace ZMod

variable {m r b : ℕ} [NeZero m] (h : r + b = m) (j : ZMod m) {β : Type*}

/-- The positions of a cycle, first those of the run of `r` from `j`, then the others. -/
def runEquiv : Fin r ⊕ Fin b ≃ ZMod m :=
  finSumFinEquiv.trans ((finCongr h).trans
    (Equiv.trans (finRotate m ^ (j.val : ℤ)) (ZMod.finEquiv m).toEquiv))

/-- The word that reads `u` on the run of `r` positions from `j` and `e` on the others. -/
def runWord (u : Fin r → β) (e : Fin b → β) : ZMod m → β :=
  Sum.elim u e ∘ (runEquiv h j).symm

/-- The letters of a word on the run. -/
theorem runWord_inl (u : Fin r → β) (e : Fin b → β) (x : Fin r) :
    runWord h j u e (runEquiv h j (.inl x)) = u x := by simp [runWord]

/-- The letters of a word off the run. -/
theorem runWord_inr (u : Fin r → β) (e : Fin b → β) (y : Fin b) :
    runWord h j u e (runEquiv h j (.inr y)) = e y := by simp [runWord]

/-- Every word is cut along the run. -/
theorem runWord_surjective (w : ZMod m → β) : ∃ u e, runWord h j u e = w := by
  refine ⟨w ∘ runEquiv h j ∘ .inl, w ∘ runEquiv h j ∘ .inr, funext fun i ↦ ?_⟩
  obtain ⟨x | y, rfl⟩ := (runEquiv h j).surjective i
  · exact runWord_inl h j _ _ x
  · exact runWord_inr h j _ _ y

/-- The two parts of a word are determined by it. -/
theorem runWord_inj {u u' : Fin r → β} {e e' : Fin b → β} :
    runWord h j u e = runWord h j u' e' ↔ u = u' ∧ e = e' := by
  refine ⟨fun hw ↦ ⟨funext fun x ↦ ?_, funext fun y ↦ ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · rw [← runWord_inl h j u e, hw, runWord_inl]
  · rw [← runWord_inr h j u e, hw, runWord_inr]

/-- The word in the coordinates of `Fin m` is the rotated concatenation of its two parts. -/
theorem runWord_finEquiv (u : Fin r → β) (e : Fin b → β) (i : Fin m) :
    runWord h j u e (ZMod.finEquiv m i) =
      (Fin.append u e ∘ Fin.cast h.symm ∘ ⇑(finRotate m ^ (-(j.val : ℤ)))) i := by
  obtain ⟨x, hx⟩ : ∃ x, runEquiv h j x = ZMod.finEquiv m i := (runEquiv h j).surjective _
  have hi : i = (finRotate m ^ (j.val : ℤ)) (Fin.cast h (finSumFinEquiv x)) :=
    ((ZMod.finEquiv m).injective hx).symm
  have hc : (finRotate m ^ (-(j.val : ℤ))) i = Fin.cast h (finSumFinEquiv x) := by
    rw [hi, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  rw [← hx, Function.comp_apply, Function.comp_apply, hc, Fin.cast_cast, Fin.cast_eq_self]
  rcases x with x | y
  · rw [runWord_inl, finSumFinEquiv_apply_left, Fin.append_left]
  · rw [runWord_inr, finSumFinEquiv_apply_right, Fin.append_right]

/-- The run consists of the positions `j, …, j + r - 1`. -/
theorem runEquiv_inl (x : Fin r) : runEquiv h j (.inl x) = j + (x.val : ZMod m) := by
  refine (finEquiv_finRotate_zpow (j.val : ℤ) (Fin.cast h (Fin.castAdd b x))).trans ?_
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rfl

end ZMod
