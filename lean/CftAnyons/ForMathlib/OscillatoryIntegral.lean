/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration by parts against an oscillating exponential

For a phase `θ` whose derivative `p` has no zero, `∫ b * exp (i θ)` equals
`i * ∫ (b / p)' * exp (i θ)` when the boundary terms cancel. Two such steps bound an integral over a
period by the inverse square of a lower bound of `p`.
-/

@[expose] public section

open Complex

/-- One integration by parts against `exp (i θ)`, where `p = θ'` has no zero and the boundary terms
cancel. -/
theorem intervalIntegral.integral_mul_cexp_of_boundary_eq {u v : ℝ} {b b' : ℝ → ℂ} {θ p p' : ℝ → ℝ}
    (hb : ∀ t, HasDerivAt b (b' t) t) (hθ : ∀ t, HasDerivAt θ (p t) t)
    (hp : ∀ t, HasDerivAt p (p' t) t) (hb' : Continuous b') (hp' : Continuous p')
    (h0 : ∀ t, p t ≠ 0)
    (huv : b v / p v * cexp (θ v * I) = b u / p u * cexp (θ u * I)) :
    ∫ t in u..v, b t * cexp (θ t * I) =
      I * ∫ t in u..v, (b' t / p t - b t * p' t / p t ^ 2) * cexp (θ t * I) := by
  have h0' : ∀ t, (p t : ℂ) ≠ 0 := fun t ↦ ofReal_ne_zero.2 (h0 t)
  have cb : Continuous b := continuous_iff_continuousAt.2 fun t ↦ (hb t).continuousAt
  have cp : Continuous p := continuous_iff_continuousAt.2 fun t ↦ (hp t).continuousAt
  have cθ : Continuous θ := continuous_iff_continuousAt.2 fun t ↦ (hθ t).continuousAt
  have c1 : Continuous fun t ↦ (b' t / p t - b t * p' t / p t ^ 2) * cexp (θ t * I) :=
    ((hb'.div (by fun_prop) h0').sub
      ((cb.mul (by fun_prop)).div (by fun_prop) fun t ↦ pow_ne_zero 2 (h0' t))).mul (by fun_prop)
  have c2 : Continuous fun t ↦ I * (b t * cexp (θ t * I)) := by fun_prop
  have hF : ∀ t, HasDerivAt (fun t ↦ b t / p t * cexp (θ t * I))
      ((b' t / p t - b t * p' t / p t ^ 2) * cexp (θ t * I) + I * (b t * cexp (θ t * I))) t := by
    intro t
    have := ((hb t).div (hp t).ofReal_comp (h0' t)).mul (((hθ t).ofReal_comp.mul_const I).cexp)
    refine this.congr_deriv ?_
    have := h0' t
    simp only [Pi.div_apply]
    field_simp
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v) (fun t _ ↦ hF t)
    ((c1.add c2).intervalIntegrable u v)
  rw [huv, sub_self, intervalIntegral.integral_add (c1.intervalIntegrable u v)
    (c2.intervalIntegrable u v), intervalIntegral.integral_const_mul] at key
  linear_combination (-I) * key + (∫ t in u..v, b t * cexp (θ t * I)) * I_mul_I

/-- Two integrations by parts over a period: if the phase `θ` has a derivative `p ≥ M > 0` with
`|p'|, |p''| ≤ K`, and the amplitude and its first two derivatives are at most `A`, then the
integral of `a * exp (i θ)` is at most `A * (1 / M ^ 2 + 4 * K / M ^ 3 + 3 * K ^ 2 / M ^ 4)`. -/
theorem intervalIntegral.norm_integral_mul_cexp_le_of_periodic {a a' a'' : ℝ → ℂ}
    {θ p p' p'' : ℝ → ℝ} {A M K : ℝ}
    (ha : ∀ t, HasDerivAt a (a' t) t) (ha' : ∀ t, HasDerivAt a' (a'' t) t) (ca : Continuous a'')
    (hθ : ∀ t, HasDerivAt θ (p t) t) (hp : ∀ t, HasDerivAt p (p' t) t)
    (hp' : ∀ t, HasDerivAt p' (p'' t) t) (cp : Continuous p'')
    (pa : a 1 = a 0) (pa' : a' 1 = a' 0) (pp : p 1 = p 0) (pp' : p' 1 = p' 0)
    (pe : cexp (θ 1 * I) = cexp (θ 0 * I)) (hM : 0 < M) (hpM : ∀ t, M ≤ p t)
    (hA : ∀ t, ‖a t‖ ≤ A) (hA' : ∀ t, ‖a' t‖ ≤ A) (hA'' : ∀ t, ‖a'' t‖ ≤ A)
    (hK : ∀ t, |p' t| ≤ K) (hK' : ∀ t, |p'' t| ≤ K) :
    ‖∫ t in (0 : ℝ)..1, a t * cexp (θ t * I)‖ ≤
      A * (1 / M ^ 2 + 4 * K / M ^ 3 + 3 * K ^ 2 / M ^ 4) := by
  have h0 : ∀ t, p t ≠ 0 := fun t ↦ (hM.trans_le (hpM t)).ne'
  have h0' : ∀ t, (p t : ℂ) ≠ 0 := fun t ↦ ofReal_ne_zero.2 (h0 t)
  have ca0 : Continuous a := continuous_iff_continuousAt.2 fun t ↦ (ha t).continuousAt
  have ca1 : Continuous a' := continuous_iff_continuousAt.2 fun t ↦ (ha' t).continuousAt
  have cp0 : Continuous p := continuous_iff_continuousAt.2 fun t ↦ (hp t).continuousAt
  have cp1 : Continuous p' := continuous_iff_continuousAt.2 fun t ↦ (hp' t).continuousAt
  -- the first amplitude and its derivative
  let b : ℝ → ℂ := fun t ↦ a' t / p t - a t * p' t / p t ^ 2
  let b' : ℝ → ℂ := fun t ↦ a'' t / p t - (2 * a' t * p' t + a t * p'' t) / p t ^ 2 +
    2 * a t * p' t ^ 2 / p t ^ 3
  have hb : ∀ t, HasDerivAt b (b' t) t := by
    intro t
    have h2 := ((ha t).mul (hp' t).ofReal_comp).div ((hp t).ofReal_comp.pow 2)
      (pow_ne_zero 2 (h0' t))
    refine (((ha' t).div (hp t).ofReal_comp (h0' t)).sub h2).congr_deriv ?_
    have := h0' t
    simp only [b', Pi.mul_apply, Pi.pow_apply]
    field_simp
    push_cast
    ring
  have cb' : Continuous b' :=
    ((ca.div (by fun_prop) h0').sub (Continuous.div (by fun_prop) (by fun_prop)
      fun t ↦ pow_ne_zero 2 (h0' t))).add
      (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ pow_ne_zero 3 (h0' t))
  rw [integral_mul_cexp_of_boundary_eq ha hθ hp ca1 cp1 h0 (by rw [pa, pp, pe]),
    integral_mul_cexp_of_boundary_eq (b := b) hb hθ hp cb' cp1 h0
      (by simp only [b, pa, pa', pp, pp', pe]), norm_mul, norm_mul, norm_I, one_mul, one_mul]
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine (norm_integral_le_of_norm_le_const (C := A * (1 / M ^ 2 + 4 * K / M ^ 3 +
    3 * K ^ 2 / M ^ 4)) fun t _ ↦ ?_).trans (by simp)
  have e : b' t / p t - b t * p' t / p t ^ 2 = a'' t / p t ^ 2 -
      (3 * a' t * p' t + a t * p'' t) / p t ^ 3 + 3 * a t * p' t ^ 2 / p t ^ 4 := by
    have := h0' t
    simp only [b, b']
    field_simp
    ring
  have hpn : ∀ n : ℕ, M ^ n ≤ ‖(p t : ℂ) ^ n‖ := fun n ↦ by
    rw [norm_pow, norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ hM.le ((hpM t).trans (le_abs_self _)) n
  have n1 : ‖(p' t : ℂ)‖ ≤ K := by simpa using hK t
  have n2 : ‖(p'' t : ℂ)‖ ≤ K := by simpa using hK' t
  have t1 : ‖a'' t / (p t : ℂ) ^ 2‖ ≤ A / M ^ 2 := by
    rw [norm_div]
    exact div_le_div₀ hA0 (hA'' t) (by positivity) (hpn 2)
  have t2 : ‖(3 * a' t * p' t + a t * p'' t) / (p t : ℂ) ^ 3‖ ≤ (3 * A * K + A * K) / M ^ 3 := by
    rw [norm_div]
    refine div_le_div₀ (by positivity) ((norm_add_le _ _).trans ?_) (by positivity) (hpn 3)
    rw [norm_mul, norm_mul, norm_mul, norm_ofNat]
    gcongr
    exacts [hA' t, hA t]
  have t3 : ‖3 * a t * p' t ^ 2 / (p t : ℂ) ^ 4‖ ≤ 3 * A * K ^ 2 / M ^ 4 := by
    rw [norm_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (hpn 4)
    rw [norm_mul, norm_mul, norm_ofNat, norm_pow]
    gcongr
    exact hA t
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, e]
  calc _ ≤ _ := norm_add_le_of_le (norm_sub_le_of_le t1 t2) t3
    _ = _ := by ring
