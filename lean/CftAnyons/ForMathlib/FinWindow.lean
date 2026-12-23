/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FinRotatePow
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fintype.BigOperators

/-!
# Windows of consecutive sites on a ring

The `k` consecutive sites from the site `j` of a ring of `N` sites, and sums over the words that
differ from a given word only on such a window.
-/

@[expose] public section

variable {k l N : ℕ} {ι : Type*}

/-- The `k` consecutive sites from the site `j` of a ring of `N = k + l` sites. -/
def finWindow (h : k + l = N) (j : ℤ) (i : Fin k) : Fin N :=
  (finRotate N ^ j) (Fin.cast h (Fin.castAdd l i))

/-- The sites of a window are distinct. -/
theorem finWindow_injective (h : k + l = N) (j : ℤ) : Function.Injective (finWindow h j) :=
  (finRotate N ^ j).injective.comp
    ((Fin.cast_injective h).comp (Fin.castAdd_injective k l))

/-- A word that agrees with `u` outside the window is its word on the window followed by the letters
of `u` outside it, up to the rotation. -/
theorem eq_append_of_eq_off_finWindow (h : k + l = N) (j : ℤ) (u w : Fin N → ι)
    (hw : ∀ i ∉ Set.range (finWindow h j), u i = w i) :
    w = Fin.append (w ∘ finWindow h j)
      (fun i ↦ u ((finRotate N ^ j) (Fin.cast h (Fin.natAdd k i)))) ∘ Fin.cast h.symm ∘
        ⇑(finRotate N ^ (-j)) := by
  funext i
  obtain ⟨t, rfl⟩ := (finRotate N ^ j).surjective i
  rw [Function.comp_apply, Function.comp_apply, zpow_neg, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply]
  obtain ⟨t, rfl⟩ := (finCongr h).surjective t
  change _ = Fin.append _ _ t
  induction t using Fin.addCases with
  | left t =>
    rw [Fin.append_left]
    rfl
  | right t =>
    rw [Fin.append_right]
    refine (hw _ ?_).symm
    rintro ⟨i, hi⟩
    have h₁ := congrArg Fin.val ((finRotate N ^ j).injective hi)
    have h₂ := i.isLt
    simp at h₁
    omega

open Classical in
/-- A sum over the letters on a set of sites is a sum over the words that agree with `u`
elsewhere. -/
theorem Function.Injective.sum_smul_extend [Fintype ι] {S M : Type*} [Semiring S]
    [AddCommMonoid M] [Module S M] {win : Fin k → Fin N} (hwin : Function.Injective win)
    (t : (Fin k → ι) → S) (F : (Fin N → ι) → M) (u : Fin N → ι) :
    ∑ a, t a • F (Function.extend win a u) =
      ∑ w, (if ∀ i ∉ Set.range win, u i = w i then t (w ∘ win) else 0) • F w := by
  refine Fintype.sum_of_injective (fun a ↦ Function.extend win a u)
    (Function.LeftInverse.injective (g := (· ∘ win)) fun a ↦ Function.extend_comp hwin a u) _ _
    (fun w hw ↦ ?_) fun a ↦ ?_
  · rw [ite_eq_right, zero_smul]
    intro ho
    refine hw ⟨w ∘ win, funext fun i ↦ ?_⟩
    by_cases hi : ∃ k, win k = i
    · obtain ⟨k, rfl⟩ := hi
      exact hwin.extend_apply _ _ k
    · exact (Function.extend_apply' _ _ _ hi).trans (ho i hi)
  · have ho : ∀ i ∉ Set.range win, u i = Function.extend win a u i :=
      fun i hi ↦ (Function.extend_apply' _ _ _ hi).symm
    rw [ite_eq_left ho, Function.extend_comp hwin a u]

/-- The window of one site. -/
theorem finWindow_one {N : ℕ} (h : 1 + (N - 1) = N) (j : Fin N) :
    finWindow h (j : ℤ) = ![j] := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine Fin.ext ?_
  rw [finWindow, zpow_natCast, val_finRotate_pow]
  simp [Nat.mod_eq_of_lt j.isLt]

/-- The window of two sites. -/
theorem finWindow_two {N : ℕ} (h : 2 + (N - 2) = N) (j : Fin N) :
    finWindow h (j : ℤ) = ![j, finRotate N j] := by
  funext i
  refine Fin.ext ?_
  rw [finWindow, zpow_natCast, val_finRotate_pow]
  fin_cases i
  · simp [Nat.mod_eq_of_lt j.isLt]
  · simp [-finRotate_apply, val_finRotate, Nat.add_comm]

/-- In `ZMod N` the sites of the window are `j, j + 1, …, j + k - 1`. -/
theorem finEquiv_finWindow [NeZero N] (h : k + l = N) (j : ℤ) (i : Fin k) :
    ZMod.finEquiv N (finWindow h j i) = (j : ZMod N) + (i.val : ZMod N) :=
  finEquiv_finRotate_zpow j _
