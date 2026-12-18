/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.GevreyNorm
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Rules for the Gevrey norm

The triangle inequality, homogeneity, submultiplicativity, the exponential
bound and the primitive bound for `CftAnyons.gevreyNorm`.
-/

@[expose] public section

open scoped ContDiff ENNReal

namespace CftAnyons

/-- A smooth function is `n` times continuously differentiable at every point,
for every `n`. -/
private theorem contDiffAt_nat {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    ContDiffAt ℝ n f x :=
  hf.contDiffAt.of_le (by simp)

/-- The triangle inequality for the Gevrey norm.
`module: gevrey-norm-rules.add` -/
theorem gevreyNorm_add_le (s R : ℝ) (J : Set ℝ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gevreyNorm s R J (f + g) ≤ gevreyNorm s R J f + gevreyNorm s R J g := by
  unfold gevreyNorm
  rw [← tsum_add]
  refine tsum_le_tsum fun n ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_right (iSup₂_le fun x hx ↦ ?_) _
  rw [iteratedDeriv_add (contDiffAt_nat hf n x) (contDiffAt_nat hg n x)]
  exact (eNorm_add_le _ _).trans
    (add_le_add (le_iSup₂ (f := fun x _ ↦ ‖iteratedDeriv n f x‖ₑ) x hx)
      (le_iSup₂ (f := fun x _ ↦ ‖iteratedDeriv n g x‖ₑ) x hx))

/-- Homogeneity of the Gevrey norm under constant multiples.
`module: gevrey-norm-rules.smul` -/
theorem gevreyNorm_const_mul (s R : ℝ) (J : Set ℝ) (c : ℂ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    gevreyNorm s R J (fun x ↦ c * f x) = ‖c‖ₑ * gevreyNorm s R J f := by
  unfold gevreyNorm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h : (⨆ x ∈ J, ‖iteratedDeriv n (fun x ↦ c * f x) x‖ₑ)
      = ‖c‖ₑ * ⨆ x ∈ J, ‖iteratedDeriv n f x‖ₑ := by
    simp_rw [iteratedDeriv_const_mul c (contDiffAt_nat hf n _), eNorm_mul,
      ← ENNReal.mul_iSup]
  rw [h, mul_left_comm]

/-- The Gevrey weight at order `m + 1` is at most `R` times the weight at
order `m`, for `s ≥ 1` and `R > 0`, as extended nonnegative reals. -/
private theorem weight_succ_le {s R : ℝ} (hs : 1 ≤ s) (hR : 0 < R) (m : ℕ) :
    ENNReal.ofReal (R ^ (m + 1) / ((m + 1).factorial : ℝ) ^ s) ≤
      ENNReal.ofReal R * ENNReal.ofReal (R ^ m / (m.factorial : ℝ) ^ s) := by
  rw [← ENNReal.ofReal_mul hR.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmpos : (0 : ℝ) < (m.factorial : ℝ) ^ s :=
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos m) _
  have h1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ s :=
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos m) _
  have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ s :=
    Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 m) (by linarith)
  have hfact : (((m + 1).factorial : ℝ)) ^ s
      = ((m + 1 : ℕ) : ℝ) ^ s * (m.factorial : ℝ) ^ s := by
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
  have heq : R ^ (m + 1) / ((m + 1).factorial : ℝ) ^ s
      = (R * (R ^ m / (m.factorial : ℝ) ^ s)) / ((m + 1 : ℕ) : ℝ) ^ s := by
    rw [hfact, pow_succ]
    field_simp
  rw [heq]
  refine div_le_self ?_ h1
  positivity

/-- The Gevrey norm of a smooth function is controlled by its supremum and
the Gevrey norm of its derivative.
`module: gevrey-norm-rules.primitive` -/
theorem gevreyNorm_le_of_deriv {s R : ℝ} (hs : 1 ≤ s) (hR : 0 < R) (J : Set ℝ)
    {F : ℝ → ℂ} (_hF : ContDiff ℝ ∞ F) :
    gevreyNorm s R J F ≤ (⨆ x ∈ J, ‖F x‖ₑ) +
      ENNReal.ofReal R * gevreyNorm s R J (deriv F) := by
  unfold gevreyNorm
  rw [tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  refine add_le_add ?_ (tsum_le_tsum fun m ↦ ?_)
  · simp
  · calc ENNReal.ofReal (R ^ (m + 1) / ((m + 1).factorial : ℝ) ^ s) *
          ⨆ x ∈ J, ‖iteratedDeriv (m + 1) F x‖ₑ
        ≤ (ENNReal.ofReal R * ENNReal.ofReal (R ^ m / (m.factorial : ℝ) ^ s)) *
          ⨆ x ∈ J, ‖iteratedDeriv m (deriv F) x‖ₑ := by
            rw [iteratedDeriv_succ']
            exact mul_le_mul_left (weight_succ_le hs hR m) _
      _ = ENNReal.ofReal R * (ENNReal.ofReal (R ^ m / (m.factorial : ℝ) ^ s) *
          ⨆ x ∈ J, ‖iteratedDeriv m (deriv F) x‖ₑ) := mul_assoc _ _ _

end CftAnyons
