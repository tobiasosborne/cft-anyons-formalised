/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The descendants of a vector of weight `1 / 16`

Let `u n = L₋₁ ^ n Ω / n!`. The relations `[L₀, L₋₁] = L₋₁` and `[L₁, L₋₁] = 2 L₀` and the weight
`1 / 16` of `Ω` determine the inner products of the `u n`: they are orthogonal, and
`(n + 1) ‖u (n + 1)‖² = (n + 1 / 8) ‖u n‖²`. The commutator of `L₋₁` with the modes of a field of
weight one half turns a mode that maps `Ω` to zero into a sum of modes that maps every `u n` to
zero. This is the algebraic part of `module: ramond-vacuum-orbit.exists`.
-/

public section

open Finset

namespace CftAnyons

section modes

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ψ : ℤ → V →ₗ[ℂ] V} {Lm : V →ₗ[ℂ] V} {u : ℕ → V}

/-- The vectors `u n = L₋₁ ^ n Ω / n!` in a form without factorials. -/
theorem exists_descendants (Lm : V →ₗ[ℂ] V) (Ω : V) :
    ∃ u : ℕ → V, u 0 = Ω ∧ ∀ n : ℕ, Lm (u n) = (n + 1 : ℂ) • u (n + 1) := by
  refine ⟨fun n ↦ Nat.rec Ω (fun n x ↦ (n + 1 : ℂ)⁻¹ • Lm x) n, rfl, fun n ↦ ?_⟩
  exact (smul_inv_smul₀ (Nat.cast_add_one_ne_zero n) _).symm

/-- `L₋₁` raises the level of the sums of a mode of level `n - k` and a descendant of level
`N - k`, with the coefficients of `(1 - x) ^ (n - 1 / 2)`. -/
private theorem map_sum_antidiagonal
    (hψ : ∀ (k : ℤ) (v : V), Lm (ψ k v) = ψ k (Lm v) - (k - 1 / 2 : ℂ) • ψ (k - 1) v)
    (hu : ∀ n : ℕ, Lm (u n) = (n + 1 : ℂ) • u (n + 1)) {n : ℤ} {b : ℕ → ℂ}
    (hb : ∀ k : ℕ, (k + 1) * b (k + 1) = (k - (n - 1 / 2)) * b k) (N : ℕ) :
    Lm (∑ p ∈ antidiagonal N, b p.1 • ψ (n - p.1) (u p.2)) =
      (N + 1 : ℂ) • ∑ p ∈ antidiagonal (N + 1), b p.1 • ψ (n - p.1) (u p.2) := by
  have h₁ : (N + 1 : ℂ) • ∑ p ∈ antidiagonal (N + 1), b p.1 • ψ (n - p.1) (u p.2) =
      ∑ p ∈ antidiagonal (N + 1), (p.1 : ℂ) • b p.1 • ψ (n - p.1) (u p.2) +
        ∑ p ∈ antidiagonal (N + 1), (p.2 : ℂ) • b p.1 • ψ (n - p.1) (u p.2) := by
    rw [smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← add_smul]
    congr 1
    exact_mod_cast (mem_antidiagonal.mp hp).symm
  rw [h₁, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ', map_sum]
  simp only [Nat.cast_zero, zero_smul, zero_add, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  have h₂ : n - (p.1 : ℤ) - 1 = n - ((p.1 + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [map_smul, hψ, hu, map_smul, h₂, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  push_cast
  rw [hb, sub_eq_add_neg, ← neg_smul, add_comm]
  congr 2 <;> ring

/-- If the mode of `n` acts on `Ω` as an operator `T` that commutes with `L₋₁`, then the sums of
modes with the coefficients of `(1 - x) ^ (n - 1 / 2)` act on the descendants as `T`. -/
theorem sum_antidiagonal_mode_descendant
    (hψ : ∀ (k : ℤ) (v : V), Lm (ψ k v) = ψ k (Lm v) - (k - 1 / 2 : ℂ) • ψ (k - 1) v)
    (hu : ∀ n : ℕ, Lm (u n) = (n + 1 : ℂ) • u (n + 1)) {n : ℤ} {b : ℕ → ℂ} (hb₀ : b 0 = 1)
    (hb : ∀ k : ℕ, (k + 1) * b (k + 1) = (k - (n - 1 / 2)) * b k) {T : V →ₗ[ℂ] V}
    (hT : ∀ v, T (Lm v) = Lm (T v)) (h₀ : ψ n (u 0) = T (u 0)) (N : ℕ) :
    ∑ p ∈ antidiagonal N, b p.1 • ψ (n - p.1) (u p.2) = T (u N) := by
  induction N with
  | zero => simp [hb₀, h₀]
  | succ N ih =>
    refine smul_right_injective V (Nat.cast_add_one_ne_zero N : (N : ℂ) + 1 ≠ 0) ?_
    change (N + 1 : ℂ) • _ = (N + 1 : ℂ) • _
    rw [← map_sum_antidiagonal hψ hu hb, ih, ← hT, hu, map_smul]

end modes

section norms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Lm L₀ Lp : V →ₗ[ℂ] V}
  {u : ℕ → V}

private theorem weight_descendant (h₀ : ∀ v, L₀ (Lm v) = Lm (L₀ v) + Lm v)
    (hw : L₀ (u 0) = (16 : ℂ)⁻¹ • u 0) (hu : ∀ n : ℕ, Lm (u n) = (n + 1 : ℂ) • u (n + 1)) (n : ℕ) :
    L₀ (u n) = (n + 16⁻¹ : ℂ) • u n := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    refine smul_right_injective V (Nat.cast_add_one_ne_zero n : (n : ℂ) + 1 ≠ 0) ?_
    change (n + 1 : ℂ) • _ = (n + 1 : ℂ) • _
    rw [← map_smul, ← hu, h₀, ih, map_smul, hu]
    push_cast
    module

private theorem lower_descendant (h₀ : ∀ v, L₀ (Lm v) = Lm (L₀ v) + Lm v)
    (h₁ : ∀ v, Lp (Lm v) = Lm (Lp v) + (2 : ℂ) • L₀ v) (hw : L₀ (u 0) = (16 : ℂ)⁻¹ • u 0)
    (hp : Lp (u 0) = 0) (hu : ∀ n : ℕ, Lm (u n) = (n + 1 : ℂ) • u (n + 1)) (n : ℕ) :
    Lp (u (n + 1)) = (n + 8⁻¹ : ℂ) • u n := by
  have h (n : ℕ) : (n + 1 : ℂ) • Lp (u (n + 1)) =
      Lm (Lp (u n)) + (2 * (n + 16⁻¹) : ℂ) • u n := by
    rw [← map_smul, ← hu, h₁, weight_descendant h₀ hw hu, smul_smul]
  induction n with
  | zero =>
    have := h 0
    rw [hp, map_zero, zero_add, Nat.cast_zero, zero_add, one_smul] at this
    rw [this, Nat.cast_zero]
    norm_num
  | succ n ih =>
    refine smul_right_injective V (Nat.cast_add_one_ne_zero (n + 1) : ((n + 1 : ℕ) : ℂ) + 1 ≠ 0) ?_
    change (((n + 1 : ℕ) : ℂ) + 1) • _ = (((n + 1 : ℕ) : ℂ) + 1) • _
    rw [h, ih, map_smul, hu]
    push_cast
    module

/-- **The inner products of the descendants.** They are orthogonal, and the recursion of their
squared norms is that of the coefficients of `(1 - x) ^ (-1 / 8)`. The number `1 / 8` is twice the
weight of `Ω`. -/
theorem inner_descendants (h₀ : ∀ v, L₀ (Lm v) = Lm (L₀ v) + Lm v)
    (h₁ : ∀ v, Lp (Lm v) = Lm (Lp v) + (2 : ℂ) • L₀ v)
    (hadj : ∀ v v', inner ℂ (Lm v) v' = inner ℂ v (Lp v'))
    (hsymm : ∀ v v', inner ℂ (L₀ v) v' = inner ℂ v (L₀ v'))
    (hw : L₀ (u 0) = (16 : ℂ)⁻¹ • u 0) (hp : Lp (u 0) = 0)
    (hu : ∀ n : ℕ, Lm (u n) = (n + 1 : ℂ) • u (n + 1)) :
    (∀ m n, m ≠ n → inner ℂ (u m) (u n) = 0) ∧
      ∀ n : ℕ, (n + 1 : ℂ) * inner ℂ (u (n + 1)) (u (n + 1)) =
        (n - (-1 / 8)) * inner ℂ (u n) (u n) := by
  refine ⟨fun m n hmn ↦ ?_, fun n ↦ ?_⟩
  · have h := hsymm (u m) (u n)
    rw [weight_descendant h₀ hw hu, weight_descendant h₀ hw hu, inner_smul_left,
      inner_smul_right, map_add, Complex.conj_natCast, map_inv₀, Complex.conj_ofNat,
      ← sub_eq_zero, ← sub_mul, add_sub_add_right_eq_sub] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Nat.cast_injective.ne hmn))
  · have h := hadj (u n) (u (n + 1))
    rw [lower_descendant h₀ h₁ hw hp hu, hu, inner_smul_left, inner_smul_right, map_add, map_one,
      Complex.conj_natCast] at h
    rw [h]
    ring

end norms

end CftAnyons
