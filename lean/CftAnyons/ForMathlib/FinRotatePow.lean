/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FinRotate
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-! # Powers of `finRotate` on blocks and in `ZMod n` -/

@[expose] public section

/-- A map that intertwines two permutations intertwines their integer powers.
Auxiliary to `module: neutral-ring-spin-action.lift`. -/
theorem Equiv.Perm.semiconj_zpow {α β : Type*} {a : Equiv.Perm α} {c : Equiv.Perm β} {f : α → β}
    (h : ∀ x, f (a x) = c (f x)) (j : ℤ) (x : α) : f ((a ^ j) x) = (c ^ j) (f x) := by
  have hn (k : ℕ) (x : α) : f ((a ^ k) x) = (c ^ k) (f x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h]
  obtain ⟨k, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa using hn k x
  · obtain ⟨y, rfl⟩ := (a ^ k).surjective x
    rw [hn, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Equiv.Perm.inv_def,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable {n R : ℕ}

/-- The `a`-th power of the rotation adds `a` modulo `N`.
Auxiliary to `module: neutral-ring-spin-action.lift`. -/
theorem val_finRotate_pow {N : ℕ} (a : ℕ) (j : Fin N) :
    ((finRotate N ^ a : Equiv.Perm (Fin N)) j : ℕ) = (j.val + a) % N := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod]
    rfl

/-- Rotation by `R` moves every block of length `R` to the next one, the last to the
first. Auxiliary to `module: neutral-ring-spin-action.lift`. -/
theorem finRotate_pow_finProdFinEquiv (hR : 0 < R) (g : Fin n) (s : Fin R) :
    (finRotate (n * R) ^ R) (finProdFinEquiv (g, s)) = finProdFinEquiv (finRotate n g, s) := by
  apply Fin.ext
  rw [val_finRotate_pow]
  simp only [finProdFinEquiv_apply_val, val_finRotate]
  rw [show (s : ℕ) + R * g + R = s + R * (g + 1) by ring, Nat.mul_comm n R, Nat.mod_mul,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt, Nat.add_mul_div_left _ _ hR,
    Nat.div_eq_of_lt s.isLt, Nat.zero_add]

/-- Rotation by `j * R`, for any integer `j`, is the rotation of the blocks by `j`.
Auxiliary to `module: neutral-ring-spin-action.lift`. -/
theorem finRotate_zpow_finProdFinEquiv (hR : 0 < R) (j : ℤ) (g : Fin n) (s : Fin R) :
    (finRotate (n * R) ^ (j * R)) (finProdFinEquiv (g, s)) =
      finProdFinEquiv ((finRotate n ^ j) g, s) := by
  rw [mul_comm j, zpow_mul, zpow_natCast]
  exact (Equiv.Perm.semiconj_zpow (f := fun g ↦ finProdFinEquiv (g, s))
    (fun g ↦ (finRotate_pow_finProdFinEquiv hR g s).symm) j g).symm

/-- Rotation by one is the addition of `1` in `ZMod n`.
Auxiliary to `module: neutral-ring-spin-action.lift`. -/
theorem finEquiv_finRotate [NeZero n] (g : Fin n) :
    ZMod.finEquiv n (finRotate n g) = ZMod.finEquiv n g + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [finRotate_apply]
  rfl

/-- `ZMod.finEquiv` is the cast. Auxiliary to `module: neutral-ring-spin-action.lift`. -/
theorem finEquiv_eq_natCast [NeZero n] (g : Fin n) :
    ZMod.finEquiv n g = (g.val : ZMod n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact (Fin.cast_val_eq_self g).symm

/-- The `j`-th power of the rotation is the addition of `j` in `ZMod n`.
Auxiliary to `module: neutral-ring-spin-action.lift`. -/
theorem finEquiv_finRotate_zpow [NeZero n] (j : ℤ) (g : Fin n) :
    ZMod.finEquiv n ((finRotate n ^ j) g) = (j : ZMod n) + (g.val : ZMod n) := by
  rw [Equiv.Perm.semiconj_zpow (c := Equiv.addRight (1 : ZMod n))
    (fun g ↦ finEquiv_finRotate g) j g, finEquiv_eq_natCast, add_comm]
  simp
