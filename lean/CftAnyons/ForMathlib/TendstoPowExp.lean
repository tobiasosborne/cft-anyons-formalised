/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Nat.Choose.Bounds

/-! # Powers that converge to an exponential

In a complete normed algebra, if `q • (a q - 1)` converges to `S`, then `a q ^ q` converges to
`exp S`. The norm of the unit need not be `1`.
-/

@[expose] public section

open Filter Topology

namespace NormedSpace

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]

private theorem norm_pow_le_max_mul {z : A} {C : ℝ} (hz : ‖z‖ ≤ C) (j : ℕ) :
    ‖z ^ j‖ ≤ max 1 ‖(1 : A)‖ * C ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · calc ‖z ^ j‖ ≤ ‖z‖ ^ j := norm_pow_le' z hj
      _ ≤ 1 * C ^ j := by rw [one_mul]; gcongr
      _ ≤ _ := by
        have := (norm_nonneg z).trans hz
        gcongr
        exact le_max_left _ _

private theorem tendsto_choose_div_pow (j : ℕ) :
    Tendsto (fun q : ℕ ↦ (q.choose j / q ^ j : ℝ)) atTop (𝓝 (j.factorial : ℝ)⁻¹) := by
  have hne : ∀ᶠ q : ℕ in atTop, (q ^ j / j.factorial : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with q hq
    positivity
  have h := ((Asymptotics.isEquivalent_iff_tendsto_one hne).1
    (isEquivalent_choose j)).mul_const (j.factorial : ℝ)⁻¹
  rw [one_mul] at h
  refine h.congr fun q ↦ ?_
  simp only [Pi.div_apply]
  field_simp

/-- The binomial expansion of `a ^ q` in powers of `q • (a - 1)`. -/
private theorem pow_eq_tsum_choose (a : A) {q : ℕ} (hq : q ≠ 0) :
    a ^ q = ∑' j : ℕ, ((q.choose j / q ^ j : ℝ) : 𝕂) • ((q : 𝕂) • (a - 1)) ^ j := by
  rw [tsum_eq_sum (s := Finset.range (q + 1)) fun j hj ↦ by
    rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]; simp]
  nth_rw 1 [← sub_add_cancel a 1]
  rw [(Commute.one_right (a - 1)).add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq' : (q : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 hq
  rw [smul_pow, smul_smul, one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul 𝕂]
  congr 1
  push_cast
  field_simp

/-- If `q • (a q - 1)` converges to `S`, then `a q ^ q` converges to `exp S`.
`module: lie-product.tendsto` -/
theorem tendsto_pow_exp_of_tendsto_smul_sub_one [CompleteSpace A] {a : ℕ → A} {S : A}
    (h : Tendsto (fun q : ℕ ↦ (q : 𝕂) • (a q - 1)) atTop (𝓝 S)) :
    Tendsto (fun q ↦ a q ^ q) atTop (𝓝 (exp S)) := by
  have hC : ∀ᶠ q : ℕ in atTop, ‖(q : 𝕂) • (a q - 1)‖ ≤ ‖S‖ + 1 :=
    (h.norm.eventually (gt_mem_nhds (lt_add_one ‖S‖))).mono fun _ ↦ le_of_lt
  have key : Tendsto
      (fun q : ℕ ↦ ∑' j : ℕ, ((q.choose j / q ^ j : ℝ) : 𝕂) • ((q : 𝕂) • (a q - 1)) ^ j)
      atTop (𝓝 (∑' j : ℕ, (((j.factorial : ℝ)⁻¹ : ℝ) : 𝕂) • S ^ j)) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun j ↦ max 1 ‖(1 : A)‖ * ((‖S‖ + 1) ^ j / j.factorial))
      ((Real.summable_pow_div_factorial _).mul_left _) (fun j ↦ ?_) ?_
    · exact ((RCLike.continuous_ofReal.tendsto _).comp (tendsto_choose_div_pow j)).smul (h.pow j)
    · filter_upwards [hC, eventually_gt_atTop 0] with q hq hq0 j
      have hchoose : (q.choose j / q ^ j : ℝ) ≤ (j.factorial : ℝ)⁻¹ := by
        have := Nat.choose_le_pow_div (α := ℝ) j q
        rw [div_le_iff₀ (by positivity)]
        exact this.trans_eq (by ring)
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      calc _ ≤ (j.factorial : ℝ)⁻¹ * (max 1 ‖(1 : A)‖ * (‖S‖ + 1) ^ j) := by
            gcongr
            exact norm_pow_le_max_mul hq j
        _ = _ := by ring
  rw [exp_eq_tsum 𝕂]
  simp only [RCLike.ofReal_inv, RCLike.ofReal_natCast] at key
  refine key.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with q hq
  exact (pow_eq_tsum_choose (a q) hq).symm

end NormedSpace
