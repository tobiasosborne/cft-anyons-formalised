/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.GevreyNorm
public import CftAnyons.ForMathlib.ENNRealCauchyProduct
public import CftAnyons.ForMathlib.IteratedDerivMulBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Basic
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

/-- The Gevrey weight of a Leibniz term: for `s ≥ 1`, `R > 0` and `k ≤ n`,
the binomial coefficient times the weight at order `n` is at most the product
of the weights at orders `k` and `n - k`, as extended nonnegative reals. -/
private theorem weight_mul_le {s R : ℝ} (hs : 1 ≤ s) (hR : 0 < R) {n k : ℕ}
    (hk : k ≤ n) :
    ENNReal.ofReal (n.choose k : ℝ) *
        ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) ≤
      ENNReal.ofReal (R ^ k / (k.factorial : ℝ) ^ s) *
        ENNReal.ofReal (R ^ (n - k) / ((n - k).factorial : ℝ) ^ s) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hC : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℝ) < (k.factorial : ℝ) ^ s :=
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos k) _
  have hnkf : (0 : ℝ) < ((n - k).factorial : ℝ) ^ s :=
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos (n - k)) _
  have hfact : (n.factorial : ℝ) ^ s = (n.choose k : ℝ) ^ s *
      ((k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hk)
    rw [← h]
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  have hR' : R ^ n = R ^ k * R ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have heq : (n.choose k : ℝ) * (R ^ n / (n.factorial : ℝ) ^ s)
      = (n.choose k : ℝ) ^ (1 - s) *
        ((R ^ k / (k.factorial : ℝ) ^ s) *
          (R ^ (n - k) / ((n - k).factorial : ℝ) ^ s)) := by
    rw [hfact, hR', Real.rpow_sub hC, Real.rpow_one]
    field_simp
  rw [heq]
  refine mul_le_of_le_one_left ?_ ?_
  · positivity
  · exact Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast Nat.choose_pos hk) (by linarith)

/-- The order-`n` term in the Gevrey norm of a product is at most the
convolution of the terms of the factors. -/
private theorem term_mul_le {s R : ℝ} (hs : 1 ≤ s) (hR : 0 < R) (J : Set ℝ)
    {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
        ⨆ x ∈ J, ‖iteratedDeriv n (f * g) x‖ₑ ≤
      ∑ k ∈ Finset.range (n + 1),
        (ENNReal.ofReal (R ^ k / (k.factorial : ℝ) ^ s) *
          ⨆ x ∈ J, ‖iteratedDeriv k f x‖ₑ) *
        (ENNReal.ofReal (R ^ (n - k) / ((n - k).factorial : ℝ) ^ s) *
          ⨆ x ∈ J, ‖iteratedDeriv (n - k) g x‖ₑ) := by
  calc ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
          ⨆ x ∈ J, ‖iteratedDeriv n (f * g) x‖ₑ
      = ⨆ x ∈ J, ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
          ‖iteratedDeriv n (f * g) x‖ₑ := by
        simp_rw [ENNReal.mul_iSup]
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          (ENNReal.ofReal (R ^ k / (k.factorial : ℝ) ^ s) *
            ⨆ x ∈ J, ‖iteratedDeriv k f x‖ₑ) *
          (ENNReal.ofReal (R ^ (n - k) / ((n - k).factorial : ℝ) ^ s) *
            ⨆ x ∈ J, ‖iteratedDeriv (n - k) g x‖ₑ) :=
        iSup₂_le fun x hx => by
          calc ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
                          ‖iteratedDeriv n (f * g) x‖ₑ
              ≤ ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
                  ∑ k ∈ Finset.range (n + 1), ‖(n.choose k : ℂ)‖ₑ *
                    ‖iteratedDeriv k f x‖ₑ * ‖iteratedDeriv (n - k) g x‖ₑ :=
                mul_le_mul_right (eNorm_iteratedDeriv_mul_le
                  (contDiffAt_nat hf n x) (contDiffAt_nat hg n x)) _
            _ = ∑ k ∈ Finset.range (n + 1),
                  ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
                    (‖(n.choose k : ℂ)‖ₑ * ‖iteratedDeriv k f x‖ₑ *
                      ‖iteratedDeriv (n - k) g x‖ₑ) := by
                rw [Finset.mul_sum]
            _ ≤ ∑ k ∈ Finset.range (n + 1),
                  (ENNReal.ofReal (R ^ k / (k.factorial : ℝ) ^ s) *
                    ⨆ x ∈ J, ‖iteratedDeriv k f x‖ₑ) *
                  (ENNReal.ofReal (R ^ (n - k) / ((n - k).factorial : ℝ) ^ s) *
                    ⨆ x ∈ J, ‖iteratedDeriv (n - k) g x‖ₑ) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
                have hchoose : ‖(n.choose k : ℂ)‖ₑ
                    = ENNReal.ofReal (n.choose k : ℝ) := by
                  rw [← ofReal_norm]
                  congr 1
                  simp
                calc ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
                        (‖(n.choose k : ℂ)‖ₑ * ‖iteratedDeriv k f x‖ₑ *
                          ‖iteratedDeriv (n - k) g x‖ₑ)
                    = (ENNReal.ofReal (n.choose k : ℝ) *
                        ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s)) *
                        ‖iteratedDeriv k f x‖ₑ * ‖iteratedDeriv (n - k) g x‖ₑ := by
                      rw [hchoose]
                      ring
                  _ ≤ (ENNReal.ofReal (R ^ k / (k.factorial : ℝ) ^ s) *
                        ENNReal.ofReal (R ^ (n - k) / ((n - k).factorial : ℝ) ^ s)) *
                        ‖iteratedDeriv k f x‖ₑ * ‖iteratedDeriv (n - k) g x‖ₑ :=
                      mul_le_mul_left (mul_le_mul_left
                        (weight_mul_le hs hR hk') _) _
                  _ = (ENNReal.ofReal (R ^ k / (k.factorial : ℝ) ^ s) *
                        ‖iteratedDeriv k f x‖ₑ) *
                        (ENNReal.ofReal (R ^ (n - k) / ((n - k).factorial : ℝ) ^ s) *
                          ‖iteratedDeriv (n - k) g x‖ₑ) := by ring
                  _ ≤ (ENNReal.ofReal (R ^ k / (k.factorial : ℝ) ^ s) *
                        ⨆ x ∈ J, ‖iteratedDeriv k f x‖ₑ) *
                        (ENNReal.ofReal (R ^ (n - k) / ((n - k).factorial : ℝ) ^ s) *
                          ⨆ x ∈ J, ‖iteratedDeriv (n - k) g x‖ₑ) :=
                      mul_le_mul
                        (mul_le_mul_right (le_iSup₂
                          (f := fun x _ => ‖iteratedDeriv k f x‖ₑ) x hx) _)
                        (mul_le_mul_right (le_iSup₂
                          (f := fun x _ => ‖iteratedDeriv (n - k) g x‖ₑ) x hx) _)
                        zero_le zero_le

/-- The Gevrey norm is submultiplicative for `s ≥ 1` and `R > 0`.
`module: gevrey-norm-rules.mul` -/
theorem gevreyNorm_mul_le {s R : ℝ} (hs : 1 ≤ s) (hR : 0 < R) (J : Set ℝ)
    {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gevreyNorm s R J (f * g) ≤ gevreyNorm s R J f * gevreyNorm s R J g := by
  unfold gevreyNorm
  rw [ENNReal.tsum_mul_tsum_eq_tsum_sum_range]
  exact tsum_le_tsum (term_mul_le hs hR J hf hg)

end CftAnyons
