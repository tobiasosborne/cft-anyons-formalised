/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Real.Sqrt

/-!
# The inverse square root of an element with a gap above zero

If `q` is positive in a C⋆-algebra and `c • q ≤ q * q` for some `c > 0`, then `0` is isolated in the
spectrum of `q`, and a continuous function of `q` is an inverse square root of `q` where `q` is not
zero.
-/

@[expose] public section

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If `c • q ≤ q * q`, the spectrum of a positive `q` has no points strictly between `0` and
`c`. -/
theorem eq_zero_or_le_of_mem_spectrum_of_smul_le {q : A} (hq : 0 ≤ q) {c : ℝ} (h : c • q ≤ q * q)
    {s : ℝ} (hs : s ∈ spectrum ℝ q) : s = 0 ∨ c ≤ s := by
  have hs₀ : 0 ≤ s := spectrum_nonneg_of_nonneg hq hs
  have hq' : IsSelfAdjoint q := hq.isSelfAdjoint
  have h₁ : cfc (fun s : ℝ ↦ c * s) q = c • q := cfc_const_mul_id c q
  have h₂ : cfc (fun s : ℝ ↦ s * s) q = q * q := by
    rw [cfc_mul (fun s : ℝ ↦ s) (fun s ↦ s) q, cfc_id' ℝ q]
  rw [← h₁, ← h₂, cfc_le_iff (fun s : ℝ ↦ c * s) (fun s ↦ s * s) q] at h
  rcases hs₀.eq_or_lt with h₀ | h₀
  · exact .inl h₀.symm
  · exact .inr (le_of_mul_le_mul_right (h s hs) h₀)

/-- If `c • q ≤ q * q` for a positive `q` and `c > 0`, then `q * (t * t) * q = q` for a continuous
real function `t` of `q`. -/
theorem exists_mul_cfc_mul_self_mul_eq {q : A} (hq : 0 ≤ q) {c : ℝ} (hc : 0 < c)
    (h : c • q ≤ q * q) : ∃ φ : ℝ → ℝ, q * (cfc φ q * cfc φ q) * q = q := by
  have hq' : IsSelfAdjoint q := hq.isSelfAdjoint
  let φ (s : ℝ) : ℝ := s / (max s c * √(max s c))
  have hφ : Continuous φ := by
    refine continuous_id.div (by fun_prop) fun s ↦ ?_
    have : 0 < max s c := hc.trans_le (le_max_right _ _)
    positivity
  have hφφ : Continuous fun s ↦ φ s * φ s := hφ.mul hφ
  refine ⟨φ, ?_⟩
  have h₁ : cfc (fun s : ℝ ↦ s * (φ s * φ s) * s) q = q * (cfc φ q * cfc φ q) * q := by
    rw [cfc_mul (fun s : ℝ ↦ s * (φ s * φ s)) (fun s ↦ s) q (by fun_prop),
      cfc_mul (fun s : ℝ ↦ s) (fun s ↦ φ s * φ s) q, cfc_mul φ φ q, cfc_id' ℝ q]
  rw [← h₁]
  conv_rhs => rw [← cfc_id' ℝ q]
  refine cfc_congr fun s hs ↦ ?_
  rcases eq_zero_or_le_of_mem_spectrum_of_smul_le hq h hs with rfl | hcs
  · simp
  · have hs : 0 < s := hc.trans_le hcs
    have h₂ : √s * √s = s := Real.mul_self_sqrt hs.le
    have h₃ : 0 < √s := Real.sqrt_pos.2 hs
    simp only [φ, max_eq_left hcs]
    field_simp
    rw [sq, h₂]
