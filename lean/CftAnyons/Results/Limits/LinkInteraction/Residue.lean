/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The circle integrals of the words of moves
-/

@[expose] public section

open Metric

namespace CftAnyons

/-- The circle integral of a finite sum of scalar functions times constant vectors. -/
theorem circleIntegral_sum_smul {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (s : Finset ι) {f : ι → ℂ → ℂ} (C : ι → F) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ p ∈ s, ContinuousOn (f p) (sphere 0 R)) :
    (∮ w in C(0, R), ∑ p ∈ s, f p w • C p) = ∑ p ∈ s, (∮ w in C(0, R), f p w) • C p := by
  rw [circleIntegral.integral_fun_sum (f := fun p w ↦ f p w • C p) fun p hp ↦
    ((hf p hp).smul continuousOn_const).circleIntegrable hR]
  exact Finset.sum_congr rfl fun p _ ↦ circleIntegral.integral_smul_const _ _ _ _

/-- No natural number lies on the circle of radius `1 / 2`. -/
theorem sub_natCast_ne_zero {w : ℂ} (hw : w ∈ sphere (0 : ℂ) (1 / 2)) (k : ℕ) : w - k ≠ 0 := by
  intro h
  rw [mem_sphere_zero_iff_norm, sub_eq_zero.1 h, Complex.norm_natCast] at hw
  have h2 : ((2 * k : ℕ) : ℝ) = (1 : ℕ) := by push_cast; linarith
  have := Nat.cast_injective h2
  lia

/-- The inverse differences to natural numbers are continuous on the circle of radius `1 / 2`. -/
theorem continuousOn_prod_inv_sub_natCast {ι : Type*} (s : Finset ι) (b : ι → ℕ) :
    ContinuousOn (fun w : ℂ ↦ ∏ l ∈ s, (w - b l)⁻¹) (sphere 0 (1 / 2)) := by
  exact continuousOn_finsetProd _ fun l _ ↦
    (by fun_prop : ContinuousOn _ _).inv₀ fun w hw ↦ sub_natCast_ne_zero hw _

/-- The residue at zero of the product of the inverse differences to the cost `b l`, where only the
first cost vanishes. -/
theorem circleIntegral_prod_inv_sub {n : ℕ} (hn : 0 < n) {b : Fin n → ℕ}
    (h0 : ∀ l, l.val = 0 → b l = 0) (hb : ∀ l, l.val ≠ 0 → 0 < b l) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ w in C(0, 1 / 2), ∏ l, (w - b l)⁻¹ =
      (-1) ^ (n - 1) * ∏ l : Fin n, if l.val = 0 then 1 else (b l : ℂ)⁻¹ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 (w : ℂ) : ∏ l, (w - b l)⁻¹ = (w - 0)⁻¹ • ∏ l : Fin n, (w - b l.succ)⁻¹ := by
    rw [Fin.prod_univ_succ, h0 0 rfl, Nat.cast_zero, smul_eq_mul]
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ ∏ l : Fin n, (w - b l.succ)⁻¹)
      (closedBall 0 (1 / 2)) := by
    refine DifferentiableOn.fun_finsetProd fun l _ ↦
      (by fun_prop : DifferentiableOn ℂ _ _).inv fun w hw h ↦ ?_
    rw [mem_closedBall_zero_iff, sub_eq_zero.1 h, Complex.norm_natCast] at hw
    have : (1 : ℝ) ≤ b l.succ := by exact_mod_cast hb l.succ (by simp)
    linarith
  simp only [h1]
  rw [hd.circleIntegral_sub_inv_smul (by simp), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul, Fin.prod_univ_succ]
  simp [inv_neg, Finset.prod_neg]

end CftAnyons
