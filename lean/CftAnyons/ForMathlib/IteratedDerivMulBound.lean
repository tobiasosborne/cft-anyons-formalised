/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Leibniz bounds for iterated derivatives

Norm and extended-norm bounds for the iterated derivative of a product,
obtained from the Leibniz rule `iteratedDeriv_mul` by the triangle
inequality.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {𝔸 : Type*} [NormedField 𝔸]
  [NormedAlgebra 𝕜 𝔸] {f g : 𝕜 → 𝔸} {n : ℕ} {x : 𝕜}

/-- The extended norm of the `n`-th derivative of a product is at most the
sum over `k` of the binomial coefficient times the extended norms of the
derivatives of the factors. -/
theorem eNorm_iteratedDeriv_mul_le (hf : ContDiffAt 𝕜 n f x)
    (hg : ContDiffAt 𝕜 n g x) :
    ‖iteratedDeriv n (f * g) x‖ₑ ≤ ∑ k ∈ Finset.range (n + 1),
      ‖(n.choose k : 𝔸)‖ₑ * ‖iteratedDeriv k f x‖ₑ *
        ‖iteratedDeriv (n - k) g x‖ₑ := by
  rw [iteratedDeriv_mul hf hg]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [eNorm_mul, eNorm_mul]

/-- The function form of `eNorm_iteratedDeriv_mul_le`. -/
theorem eNorm_iteratedDeriv_fun_mul_le (hf : ContDiffAt 𝕜 n f x)
    (hg : ContDiffAt 𝕜 n g x) :
    ‖iteratedDeriv n (fun y => f y * g y) x‖ₑ ≤ ∑ k ∈ Finset.range (n + 1),
      ‖(n.choose k : 𝔸)‖ₑ * ‖iteratedDeriv k f x‖ₑ *
        ‖iteratedDeriv (n - k) g x‖ₑ := by
  rw [iteratedDeriv_fun_mul hf hg]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [eNorm_mul, eNorm_mul]

/-- The norm of the `n`-th derivative of a product is at most the sum over
`k` of the binomial coefficient times the norms of the derivatives of the
factors. -/
theorem norm_iteratedDeriv_mul_le (hf : ContDiffAt 𝕜 n f x)
    (hg : ContDiffAt 𝕜 n g x) :
    ‖iteratedDeriv n (f * g) x‖ ≤ ∑ k ∈ Finset.range (n + 1),
      ‖(n.choose k : 𝔸)‖ * ‖iteratedDeriv k f x‖ *
        ‖iteratedDeriv (n - k) g x‖ := by
  rw [iteratedDeriv_mul hf hg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul]

/-- The function form of `norm_iteratedDeriv_mul_le`. -/
theorem norm_iteratedDeriv_fun_mul_le (hf : ContDiffAt 𝕜 n f x)
    (hg : ContDiffAt 𝕜 n g x) :
    ‖iteratedDeriv n (fun y => f y * g y) x‖ ≤ ∑ k ∈ Finset.range (n + 1),
      ‖(n.choose k : 𝔸)‖ * ‖iteratedDeriv k f x‖ *
        ‖iteratedDeriv (n - k) g x‖ := by
  rw [iteratedDeriv_fun_mul hf hg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul]
