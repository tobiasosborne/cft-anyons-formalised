/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.UnitAddCircleDiffeoLift
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import CftAnyons.ForMathlib.FourierNonnegCoeff
import Mathlib.Topology.Algebra.Field

/-!
# The oscillatory integrals of a Möbius map vanish

Let `φ` be a lift of the Möbius map `(α z + β) / (conj β z + conj α)` of the unit circle, where
`z = exp (2 π i t)`, and let `ω = exp (2 π i φ)` and `D = conj β z + conj α`. Then `ω D = α z + β`,
and the derivative of this equation gives `φ' ω D² = z`. So `√φ' exp (π i (t + φ)) = ± z / D` with a
constant sign. The matrix entries of the antilinear part of the spinor action of `φ` are therefore
Fourier coefficients of `ω ^ m / D` at negative integers. They vanish, because this function has no
negative frequencies.
-/

@[expose] public section

open UnitAddCircle
open scoped ComplexConjugate

namespace CftAnyons

section

variable {φ : DiffeoLift} {α β : ℂ} (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1)
  (hφ : ∀ t : ℝ, (Circle.exp (2 * Real.pi * φ.val t) : ℂ) *
    (conj β * Circle.exp (2 * Real.pi * t) + conj α) = α * Circle.exp (2 * Real.pi * t) + β)
include h

private theorem norm_lt_of_sq_sub : ‖β‖ < ‖α‖ :=
  lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

private theorem denom_ne_zero (z : Circle) : conj β * z + conj α ≠ 0 := fun h₀ ↦ by
  have h₁ := congrArg norm (eq_neg_of_add_eq_zero_left h₀)
  rw [norm_neg, norm_mul, RCLike.norm_conj, RCLike.norm_conj, Circle.norm_coe, mul_one] at h₁
  exact (norm_lt_of_sq_sub h).ne h₁

include hφ

/-- The derivative of the lift of a Möbius map, multiplied with the square of the denominator. -/
private theorem deriv_mul_denom_sq (t : ℝ) :
    ((deriv φ.val t : ℝ) : ℂ) * Circle.exp (2 * Real.pi * φ.val t) *
      (conj β * Circle.exp (2 * Real.pi * t) + conj α) ^ 2 = Circle.exp (2 * Real.pi * t) := by
  have hexp {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' t) :
      HasDerivAt (fun s ↦ (Circle.exp (2 * Real.pi * f s) : ℂ))
        (2 * Real.pi * Complex.I * (f' * Circle.exp (2 * Real.pi * f t))) t := by
    simp only [Circle.coe_exp]
    refine ((hf.const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I).cexp.congr_deriv ?_
    push_cast
    ring
  have hz := hexp (hasDerivAt_id t)
  have h₁ := (hexp (φ.hasDerivAt t)).mul ((hz.const_mul (conj β)).add_const (conj α))
  have h₂ := h₁.unique (((hz.const_mul α).add_const β).congr_of_eventuallyEq
    (.of_forall fun s ↦ hφ s))
  have hα : α * conj α - β * conj β = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj']
    exact_mod_cast h
  have h₃ := hφ t
  simp only [id, Complex.ofReal_one, one_mul] at h₂
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  generalize (Circle.exp (2 * Real.pi * φ.val t) : ℂ) = w, (Circle.exp (2 * Real.pi * t) : ℂ) = z,
    ((deriv φ.val t : ℝ) : ℂ) = d at h₂ h₃ ⊢
  refine mul_left_cancel₀ hpi ?_
  linear_combination (conj β * z + conj α) * h₂ - 2 * Real.pi * Complex.I * conj β * z * h₃ +
    2 * Real.pi * Complex.I * z * hα

/-- The half-density of a Möbius map is a constant sign times `z / (conj β z + conj α)`. -/
private theorem exists_sign_sqrt_deriv_mul_exp : ∃ ε : ℂ, ∀ t : ℝ,
    (√(deriv φ.val t) : ℂ) * Complex.exp (Real.pi * Complex.I * (t + φ.val t)) =
      ε * (Circle.exp (2 * Real.pi * t) * (conj β * Circle.exp (2 * Real.pi * t) + conj α)⁻¹) := by
  let q (t : ℝ) : ℂ := √(deriv φ.val t) * Complex.exp (Real.pi * Complex.I * (t + φ.val t)) *
    ((conj β * Circle.exp (2 * Real.pi * t) + conj α) * (Circle.exp (2 * Real.pi * t) : ℂ)⁻¹)
  have hq : Continuous q := by
    have h₁ : Continuous (deriv φ.val) := φ.contDiff.continuous_deriv (by simp)
    have h₂ := φ.val.continuous
    have h₃ : Continuous fun t : ℝ ↦ (Circle.exp (2 * Real.pi * t) : ℂ) := by fun_prop
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (√(deriv φ.val t) : ℂ) * Complex.exp (Real.pi * Complex.I * (t + φ.val t))).mul
        (((continuous_const.mul h₃).add continuous_const).mul
          (h₃.inv₀ fun _ ↦ Circle.coe_ne_zero _))
  have hsq : Set.EqOn (q ^ 2) 1 Set.univ := fun t _ ↦ by
    have h₁ : (√(deriv φ.val t) : ℂ) ^ 2 = (deriv φ.val t : ℝ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (φ.deriv_pos t).le]
    have h₂ : Complex.exp (Real.pi * Complex.I * (t + φ.val t)) ^ 2 =
        Circle.exp (2 * Real.pi * φ.val t) * Circle.exp (2 * Real.pi * t) := by
      rw [← Complex.exp_nat_mul, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h₃ := deriv_mul_denom_sq h hφ t
    have hz := Circle.coe_ne_zero (Circle.exp (2 * Real.pi * t))
    change q t ^ 2 = 1
    simp only [q]
    rw [mul_pow, mul_pow, mul_pow, h₁, h₂]
    field_simp
    linear_combination h₃
  have hε : ∃ ε : ℂ, ∀ t, q t = ε := by
    obtain h | h := isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hq.continuousOn hsq
    · exact ⟨1, fun t ↦ h (Set.mem_univ t)⟩
    · exact ⟨-1, fun t ↦ h (Set.mem_univ t)⟩
  obtain ⟨ε, hε⟩ := hε
  refine ⟨ε, fun t ↦ ?_⟩
  have hD := denom_ne_zero h (Circle.exp (2 * Real.pi * t))
  have hz := Circle.coe_ne_zero (Circle.exp (2 * Real.pi * t))
  rw [← hε t]
  simp only [q]
  field_simp

/-- **The matrix entries of the antilinear part vanish for a Möbius map.** Here `α` and `β` are the
coefficients of the map in the Cayley coordinate. Auxiliary to `module: spinor-diffeos.exists`. -/
theorem integral_sqrt_deriv_mul_exp_eq_zero (n m : ℕ) :
    ∫ t in (0 : ℝ)..1, (√(deriv φ.val t) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
      ((n + 1 / 2 : ℝ) * t + (m + 1 / 2 : ℝ) * φ.val t)) = 0 := by
  obtain ⟨ε, hε⟩ := exists_sign_sqrt_deriv_mul_exp h hφ
  have hne (x : AddCircle (1 : ℝ)) : conj α + conj β * fourier 1 x ≠ 0 := by
    rw [add_comm, fourier_one]
    exact denom_ne_zero h _
  let w (x : AddCircle (1 : ℝ)) : ℂ := (β + α * fourier 1 x) / (conj α + conj β * fourier 1 x)
  have hw : Continuous w := (by fun_prop : Continuous fun x : AddCircle (1 : ℝ) ↦
    β + α * fourier 1 x).div (by fun_prop) hne
  have hcoeff := fourierCoeff_inv_add_mul_fourier_one_mul_pow
    (by simpa only [RCLike.norm_conj] using norm_lt_of_sq_sub h) hw
    (fun x ↦ div_mul_cancel₀ _ (hne x)) m (k := -(n + 1 : ℤ)) (by omega)
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, div_one, one_smul] at hcoeff
  rw [← mul_zero ε, ← hcoeff, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hz : (fourier 1 (t : AddCircle (1 : ℝ)) : ℂ) = Circle.exp (2 * Real.pi * t) := by
    rw [fourier_one, AddCircle.toCircle_apply_mk, div_one]
  have hD := denom_ne_zero h (Circle.exp (2 * Real.pi * t))
  have hwt : w t = Circle.exp (2 * Real.pi * φ.val t) := by
    simp only [w, hz]
    rw [add_comm (conj α), add_comm β, ← hφ, mul_div_cancel_right₀ _ hD]
  have hexp : Complex.exp (2 * Real.pi * Complex.I *
      ((n + 1 / 2 : ℝ) * t + (m + 1 / 2 : ℝ) * φ.val t)) =
      Complex.exp (Real.pi * Complex.I * (t + φ.val t)) * ((Circle.exp (2 * Real.pi * t) : ℂ) ^ n *
        (Circle.exp (2 * Real.pi * φ.val t) : ℂ) ^ m) := by
    rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hf : (fourier (-(-(n + 1 : ℤ))) (t : AddCircle (1 : ℝ)) : ℂ) =
      (Circle.exp (2 * Real.pi * t) : ℂ) ^ (n + 1) := by
    rw [neg_neg, ← hz, fourier_one, fourier_apply, ← Circle.coe_pow, ← AddCircle.toCircle_nsmul,
      ← natCast_zsmul]
    push_cast
    rfl
  change _ = ε * (fourier _ (t : AddCircle (1 : ℝ)) • ((conj α + conj β * fourier 1 _)⁻¹ * w t ^ m))
  rw [hexp, ← mul_assoc, hε, hf, hwt, hz, smul_eq_mul, add_comm (conj α)]
  ring

end

end CftAnyons
