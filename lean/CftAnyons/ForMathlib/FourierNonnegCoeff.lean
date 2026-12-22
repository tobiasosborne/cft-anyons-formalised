/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FourierRealForm
import CftAnyons.ForMathlib.FourierHilbertBasisVolume

/-!
# Functions on the circle without negative frequencies

If the Fourier coefficients of `(a + b z) f` at the negative integers vanish and `|b| < |a|`, then
those of `f` vanish. So multiplication by the inverse of a polynomial `a + b z` without zeros in the
closed unit disc preserves the functions without negative frequencies, and so do the composition
operators of weight one of the Möbius transformations of the unit disc. A bounded operator preserves
these functions if it does so for the characters.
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

/-- Let `w` be the Möbius transform `(c + d z) / (a + b z)` of the coordinate `z` of the circle,
with `|b| < |a|`. Then `(a + b z)⁻¹ w ^ n` has no negative frequencies. -/
theorem fourierCoeff_inv_add_mul_fourier_one_mul_pow {a b c d : ℂ} (hab : ‖b‖ < ‖a‖)
    {w : AddCircle T → ℂ} (hw : Continuous w)
    (h : ∀ t, w t * (a + b * fourier 1 t) = c + d * fourier 1 t) (n : ℕ) {k : ℤ} (hk : k < 0) :
    fourierCoeff (fun t ↦ (a + b * fourier 1 t)⁻¹ * w t ^ n) k = 0 := by
  have hne (t : AddCircle T) : a + b * fourier 1 t ≠ 0 := fun h₀ ↦ by
    have h₁ := congrArg norm (eq_neg_of_add_eq_zero_left h₀)
    rw [norm_neg, norm_mul, fourier_one, Circle.norm_coe, mul_one] at h₁
    exact hab.ne' h₁
  have hint (n : ℕ) : Integrable (fun t ↦ (a + b * fourier 1 t)⁻¹ * w t ^ n) haarAddCircle :=
    (((continuous_const.add (continuous_const.mul (fourier 1).continuous)).inv₀ hne).mul
      (hw.pow n)).integrable_of_hasCompactSupport (.of_compactSpace _)
  induction n generalizing k with
  | zero =>
    refine fourierCoeff_eq_zero_of_add_mul_fourier_one_mul (hint 0) hab (fun m hm ↦ ?_) hk
    have h₀ : (fun t ↦ (a + b * fourier 1 t) * ((a + b * fourier 1 t)⁻¹ * w t ^ 0)) =
        fourier (0 : ℤ) := by
      ext t
      rw [pow_zero, mul_one, mul_inv_cancel₀ (hne t), fourier_zero]
    rw [h₀, fourierCoeff_fourier, Pi.single_eq_of_ne hm.ne]
  | succ n ih =>
    refine fourierCoeff_eq_zero_of_add_mul_fourier_one_mul (hint (n + 1)) hab (fun m hm ↦ ?_) hk
    have h₀ : (fun t ↦ (a + b * fourier 1 t) * ((a + b * fourier 1 t)⁻¹ * w t ^ (n + 1))) =
        fun t ↦ (c + d * fourier 1 t) * ((a + b * fourier 1 t)⁻¹ * w t ^ n) := by
      ext t
      rw [mul_inv_cancel_left₀ (hne t), ← h, mul_assoc, mul_inv_cancel_left₀ (hne t), pow_succ']
    rw [h₀, fourierCoeff_add_mul_fourier_one_mul (hint n), ih hm, ih (by omega), mul_zero, mul_zero,
      add_zero]

/-- On the circle of length one, functions that agree almost everywhere for the volume have the same
Fourier coefficients. -/
theorem AddCircle.fourierCoeff_congr_volume_ae {f g : AddCircle (1 : ℝ) → ℂ} (h : f =ᵐ[volume] g)
    (n : ℤ) : fourierCoeff f n = fourierCoeff g n := by
  rw [volume_eq_haarAddCircle_one] at h
  exact congrFun (fourierCoeff_congr_ae h) n

/-- A bounded operator that maps the characters of nonnegative frequency to functions whose Fourier
coefficient at `k` vanishes does so for every function without negative frequencies. -/
theorem AddCircle.fourierCoeff_clm_apply_eq_zero
    (V : Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) {k : ℤ}
    (hV : ∀ (n : ℕ) (e : Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))),
      e =ᵐ[volume] fourier (n : ℤ) → fourierCoeff (V e) k = 0)
    {f : Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))} (hf : ∀ n < 0, fourierCoeff f n = 0) :
    fourierCoeff (V f) k = 0 := by
  obtain ⟨b, hb, hb'⟩ := exists_hilbertBasis_ae_eq_fourier
  have hsum := ((b.hasSum_repr f).mapL V).mapL (innerSL ℂ (b k))
  simp only [innerSL_apply_apply, ← b.repr_apply_apply, map_smul, smul_eq_mul, hb] at hsum
  refine hsum.unique ?_
  convert! hasSum_zero with n
  obtain hn | hn := lt_or_ge n 0
  · rw [hf n hn, zero_mul]
  · lift n to ℕ using hn
    rw [hV n _ (hb' n), mul_zero]
