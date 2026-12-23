/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import CftAnyons.ForMathlib.PeriodicFourierUniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Weight vectors of a one-parameter group whose full turn is a scalar

Let `U x`, `x ∈ ℝ`, be a strongly continuous one-parameter group of bounded operators on a Hilbert
space with `U 1 = exp (2πis)`. A weight vector of weight `a` is a vector `ξ` with
`U x ξ = exp (2πiax) ξ` for all `x`. The weight vectors are complete, although no weight vector is
given in advance.

## Main results

* `ContinuousLinearMap.eq_zero_of_forall_inner_weight_eq_zero`: a vector orthogonal to all weight
  vectors is zero.
* `Complex.exists_eq_exp_of_map_add_eq_mul`: a continuous homomorphism from the line to the unit
  circle is `x ↦ exp (2πicx)`.
-/

@[expose] public section

open Complex
open scoped InnerProductSpace

/-- Let `U` be a strongly continuous one-parameter group of bounded operators whose value at `1` is
the scalar `exp (2πis)`. A vector orthogonal to all weight vectors of `U` is zero. -/
theorem ContinuousLinearMap.eq_zero_of_forall_inner_weight_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : ℝ → H →L[ℂ] H}
    (hadd : ∀ x y, U (x + y) = U x * U y) (hzero : U 0 = 1) {s : ℝ}
    (hone : U 1 = exp (2 * Real.pi * s * I) • 1) (hcont : ∀ ξ, Continuous fun x ↦ U x ξ) {η : H}
    (hη : ∀ (a : ℝ) (ξ : H), (∀ x : ℝ, U x ξ = exp (2 * Real.pi * a * x * I) • ξ) →
      ⟪η, ξ⟫_ℂ = 0) : η = 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let F (n : ℤ) (θ : ℝ) : H := exp (-((s + n) * θ * I)) • U (θ / (2 * Real.pi)) η
  have hF (n : ℤ) : Continuous (F n) :=
    Continuous.smul (by fun_prop) ((hcont η).comp (by fun_prop))
  have hper (n : ℤ) : Function.Periodic (F n) (2 * Real.pi) := fun θ ↦ by
    have h1 : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
      field_simp
    simp only [F]
    rw [h1, hadd, hone, mul_smul_comm, mul_one, smul_apply, smul_smul, ← exp_add]
    congr 1
    refine exp_eq_exp_iff_exists_int.mpr ⟨-n, ?_⟩
    push_cast
    ring
  have hweight (n : ℤ) (y : ℝ) : U y (∫ θ in (0 : ℝ)..2 * Real.pi, F n θ) =
      exp (2 * Real.pi * (s + n : ℝ) * y * I) • ∫ θ in (0 : ℝ)..2 * Real.pi, F n θ := by
    have hshift (θ : ℝ) : U y (F n θ) =
        exp (2 * Real.pi * (s + n : ℝ) * y * I) • F n (θ + 2 * Real.pi * y) := by
      have h1 : (θ + 2 * Real.pi * y) / (2 * Real.pi) = y + θ / (2 * Real.pi) := by
        field_simp
        ring
      simp only [F]
      rw [h1, hadd, map_smul, smul_smul, ← exp_add]
      congr 2
      push_cast
      ring
    rw [← intervalIntegral_comp_comm _ ((hF n).intervalIntegrable _ _)]
    simp_rw [hshift]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_add_right, zero_add,
      add_comm (2 * Real.pi), (hper n).intervalIntegral_add_eq _ 0, zero_add]
  have h0 : (fun θ ↦ ⟪η, F 0 θ⟫_ℂ) = 0 := by
    refine Function.Periodic.eq_zero_of_integral_exp_mul_eq_zero
      (fun θ ↦ by simp only [hper 0 θ]) (continuous_const.inner (hF 0)) fun n ↦ ?_
    rw [← hη _ _ (hweight n), ← innerSL_apply_apply ℂ,
      ← intervalIntegral_comp_comm _ ((hF n).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [F, innerSL_apply_apply, inner_smul_right]
    rw [← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  simpa [F, hzero] using congr($h0 0)

/-- A continuous homomorphism from the additive group of the line to the unit circle is
`x ↦ exp (2πicx)` for some real `c`. -/
theorem Complex.exists_eq_exp_of_map_add_eq_mul {ω : ℝ → ℂ} (hω : Continuous ω)
    (hadd : ∀ x y, ω (x + y) = ω x * ω y) (hnorm : ∀ x, ‖ω x‖ = 1) :
    ∃ c : ℝ, ∀ x : ℝ, ω x = exp (2 * Real.pi * c * x * I) := by
  have hne (x : ℝ) : ω x ≠ 0 := norm_ne_zero_iff.mp (by simp [hnorm])
  have hzero : ω 0 = 1 := by simpa [hne] using hadd 0 0
  have hturn : ω 1 = exp (2 * Real.pi * (arg (ω 1) / (2 * Real.pi) : ℝ) * I) := by
    have h := norm_mul_exp_arg_mul_I (ω 1)
    rw [hnorm, ofReal_one, one_mul] at h
    rw [← h]
    congr 2
    rw [h]
    push_cast
    field_simp
  by_contra! hc
  refine one_ne_zero (α := ℂ) (ContinuousLinearMap.eq_zero_of_forall_inner_weight_eq_zero
    (U := fun x ↦ ω x • 1) (fun x y ↦ ?_) (by simp [hzero]) (by rw [← hturn])
    (fun ξ ↦ ?_) fun a ξ hξ ↦ ?_)
  · rw [hadd, smul_mul_smul_comm, one_mul]
  · exact hω.smul continuous_const
  · obtain ⟨x, hx⟩ := hc a
    have h := hξ x
    simp only [smul_apply, one_apply_eq_self] at h
    have : ξ = 0 := by_contra fun h0 ↦ hx (smul_left_injective ℂ h0 h)
    simp [this]
