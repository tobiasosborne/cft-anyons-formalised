/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FourierRealForm

/-!
# Functions on the circle without negative frequencies

If the Fourier coefficients of `(a + b z) f` at the negative integers vanish and `|b| < |a|`, then
those of `f` vanish. So multiplication by the inverse of a polynomial `a + b z` without zeros in the
closed unit disc preserves the functions without negative frequencies.
-/

@[expose] public section

open AddCircle Filter MeasureTheory
open scoped Topology

variable {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ}

/-- The absolute value of a Fourier coefficient is at most the integral of the absolute value. -/
theorem norm_fourierCoeff_le (f : AddCircle T → ℂ) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ ∫ t, ‖f t‖ ∂haarAddCircle := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ ?_))
  simp [fourier_apply]

/-- The Fourier coefficients of the product with a polynomial of degree one. -/
theorem fourierCoeff_add_mul_fourier_one_mul (hf : Integrable f haarAddCircle) (a b : ℂ) (n : ℤ) :
    fourierCoeff (fun t ↦ (a + b * fourier 1 t) * f t) n =
      a * fourierCoeff f n + b * fourierCoeff f (n - 1) := by
  have h : (fun t ↦ (a + b * fourier 1 t) * f t) =
      (fun t ↦ a * f t) + fun t ↦ b * (fourier 1 t * f t) := by
    ext t
    simp only [Pi.add_apply]
    ring
  have hf' : Integrable (fun t ↦ fourier 1 t * f t) haarAddCircle := hf.fourier_smul 1
  rw [h, fourierCoeff.add (hf.const_mul a) (hf'.const_mul b), Pi.add_apply, fourierCoeff.const_mul,
    fourierCoeff.const_mul, fourierCoeff_fourier_mul]

/-- If `|b| < |a|` and `(a + b z) f` has no negative frequencies, then `f` has none. -/
theorem fourierCoeff_eq_zero_of_add_mul_fourier_one_mul (hf : Integrable f haarAddCircle) {a b : ℂ}
    (hab : ‖b‖ < ‖a‖)
    (h : ∀ n < 0, fourierCoeff (fun t ↦ (a + b * fourier 1 t) * f t) n = 0) {n : ℤ} (hn : n < 0) :
    fourierCoeff f n = 0 := by
  have ha : 0 < ‖a‖ := (norm_nonneg b).trans_lt hab
  have hstep (m : ℤ) (hm : m < 0) :
      ‖fourierCoeff f m‖ = ‖b‖ / ‖a‖ * ‖fourierCoeff f (m - 1)‖ := by
    have h₁ := h m hm
    rw [fourierCoeff_add_mul_fourier_one_mul hf, add_eq_zero_iff_eq_neg] at h₁
    rw [div_mul_eq_mul_div, eq_div_iff ha.ne', mul_comm, ← norm_mul, h₁, norm_neg, norm_mul]
  have hiter (N : ℕ) : ‖fourierCoeff f n‖ = (‖b‖ / ‖a‖) ^ N * ‖fourierCoeff f (n - N)‖ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, hstep _ (by omega), pow_succ, mul_assoc]
      congr 4
      push_cast
      ring
  have hlim : Tendsto (fun N : ℕ ↦ (‖b‖ / ‖a‖) ^ N * ∫ t, ‖f t‖ ∂haarAddCircle) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one ha).mpr hab)).mul_const (∫ t, ‖f t‖ ∂haarAddCircle)
  refine norm_le_zero_iff.mp (ge_of_tendsto' hlim fun N ↦ ?_)
  rw [hiter N]
  gcongr
  exact norm_fourierCoeff_le f _

/-- On the circle of length one the characters are a Hilbert basis of the space of square integrable
functions for the volume, and the Fourier coefficients are the coordinates. -/
theorem AddCircle.exists_hilbertBasis_ae_eq_fourier :
    ∃ b : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))),
      (∀ f n, b.repr f n = fourierCoeff f n) ∧ ∀ n, b n =ᵐ[volume] fourier n := by
  rw [volume_eq_haarAddCircle_one]
  exact ⟨fourierBasis, fourierBasis_repr, fun n ↦ by
    rw [coe_fourierBasis]
    exact coeFn_fourierLp 2 n⟩
