/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FourierAffine
public import CftAnyons.Results.Modes.RatioBankDecay.Windows
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Integral.CompactlySupported

/-! # Fourier bounds for the bank windows

Under the Gevrey Fourier bound, each bank window satisfies
`‖𝓕 W ξ‖ ≤ F / (π |ξ|) * exp (-κ * (h |ξ|) ^ (1 / s₀))` for `ξ ≠ 0`, by the
derivative formulas for the windows, the affine Fourier formula, and
`Real.fourier_deriv`. Steps `⟨1⟩8`–`⟨1⟩11` of the Lamport proof of
`ratio-bank-decay`. `module: ratio-bank-decay.decay` -/

@[expose] public section

open scoped Real ContDiff FourierTransform Topology
open Filter MeasureTheory Set

namespace CftAnyons.RatioBank

variable (d : RatioBank)

private theorem contDiff_sin_lambda {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x ↦ (Real.sin (π / 2 * G x) : ℂ)) := by
  have hreal : ContDiff ℝ ∞ (fun x ↦ Real.sin (π / 2 * G x)) :=
    Real.contDiff_sin.comp (contDiff_const.mul hG)
  simpa only [Complex.ofRealCLM_apply, Function.comp_def] using
    Complex.ofRealCLM.contDiff.comp hreal

private theorem contDiff_cos_lambda {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x ↦ (Real.cos (π / 2 * G x) : ℂ)) := by
  have hreal : ContDiff ℝ ∞ (fun x ↦ Real.cos (π / 2 * G x)) :=
    Real.contDiff_cos.comp (contDiff_const.mul hG)
  simpa only [Complex.ofRealCLM_apply, Function.comp_def] using
    Complex.ofRealCLM.contDiff.comp hreal

private theorem contDiff_exp_arg_lambda {G : ℝ → ℝ} {σ : ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x ↦ π * σ * G x * Complex.I) := by
  have hreal : ContDiff ℝ ∞ (fun x ↦ ((π * σ * G x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_const).mul hG)
  have heq : (fun x ↦ (π : ℂ) * σ * G x * Complex.I) =
      (fun x ↦ ((π * σ * G x : ℝ) : ℂ) * Complex.I) := by
    funext x
    push_cast
    ring
  rw [heq]
  exact hreal.mul contDiff_const

private theorem contDiff_exp_lambda {G : ℝ → ℝ} {σ : ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞
      (fun x ↦ Complex.exp (π * σ * G x * Complex.I) * Real.cos (π / 2 * G x)) :=
  (Complex.contDiff_exp.comp (contDiff_exp_arg_lambda hG)).mul (contDiff_cos_lambda hG)

private theorem contDiff_exp2_lambda {G : ℝ → ℝ} {σ : ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞
      (fun x ↦ -Complex.exp (π * σ * G x * Complex.I) * Real.sin (π / 2 * G x)) :=
  ((Complex.contDiff_exp.comp (contDiff_exp_arg_lambda hG)).neg).mul
    (contDiff_sin_lambda hG)

private theorem deriv_eq_zero_of_forall_lt' {f : ℝ → ℂ} {c : ℂ}
    (h : ∀ y : ℝ, y < -1 → f y = c) {x : ℝ} (hx : x < -1) : deriv f x = 0 := by
  have hev : f =ᶠ[𝓝 x] (fun _ ↦ c) :=
    eventuallyEq_of_mem (Iio_mem_nhds hx) (fun y hy ↦ h y hy)
  rw [hev.deriv_eq, deriv_const]

private theorem deriv_eq_zero_of_forall_gt' {f : ℝ → ℂ} {c : ℂ}
    (h : ∀ y : ℝ, 1 < y → f y = c) {x : ℝ} (hx : 1 < x) : deriv f x = 0 := by
  have hev : f =ᶠ[𝓝 x] (fun _ ↦ c) :=
    eventuallyEq_of_mem (Ioi_mem_nhds hx) (fun y hy ↦ h y hy)
  rw [hev.deriv_eq, deriv_const]

private theorem neg_one_pow_mem (n : ℕ) : ((-1 : ℝ) ^ n) ∈ ({1, -1} : Set ℝ) := by
  rcases Nat.even_or_odd n with h | h
  · left
    exact Even.neg_one_pow (α := ℝ) h
  · right
    exact Odd.neg_one_pow (α := ℝ) h

/-- Every profile derivative of a smooth symmetric transition is continuous
and vanishes outside `[-1, 1]` on the open complement. -/
private theorem continuous_and_vanish_of_mem_transitionProfiles
    (hG : ContDiff ℝ ∞ d.G) {σ : ℝ} {f : ℝ → ℂ}
    (hf : f ∈ transitionProfiles d.G σ) :
    Continuous f ∧ (∀ x : ℝ, x < -1 → f x = 0) ∧ (∀ x : ℝ, 1 < x → f x = 0) := by
  rcases hf with rfl | rfl | rfl | rfl
  · refine ⟨(contDiff_sin_lambda hG).continuous_deriv (by norm_num), ?_, ?_⟩
    · intro x hx
      exact deriv_eq_zero_of_forall_lt' (c := 0)
        (fun y hy ↦ by simp [d.isSymmetricTransition.eq_zero hy.le]) hx
    · intro x hx
      exact deriv_eq_zero_of_forall_gt' (c := 1)
        (fun y hy ↦ by simp [d.isSymmetricTransition.eq_one hy.le]) hx
  · refine ⟨(contDiff_cos_lambda hG).continuous_deriv (by norm_num), ?_, ?_⟩
    · intro x hx
      exact deriv_eq_zero_of_forall_lt' (c := 1)
        (fun y hy ↦ by simp [d.isSymmetricTransition.eq_zero hy.le]) hx
    · intro x hx
      exact deriv_eq_zero_of_forall_gt' (c := 0)
        (fun y hy ↦ by simp [d.isSymmetricTransition.eq_one hy.le]) hx
  · refine ⟨(contDiff_exp_lambda hG).continuous_deriv (by norm_num), ?_, ?_⟩
    · intro x hx
      exact deriv_eq_zero_of_forall_lt' (c := 1)
        (fun y hy ↦ by simp [d.isSymmetricTransition.eq_zero hy.le]) hx
    · intro x hx
      exact deriv_eq_zero_of_forall_gt' (c := 0)
        (fun y hy ↦ by simp [d.isSymmetricTransition.eq_one hy.le]) hx
  · refine ⟨(contDiff_exp2_lambda hG).continuous_deriv (by norm_num), ?_, ?_⟩
    · intro x hx
      exact deriv_eq_zero_of_forall_lt' (c := 0)
        (fun y hy ↦ by simp [d.isSymmetricTransition.eq_zero hy.le]) hx
    · intro x hx
      apply deriv_eq_zero_of_forall_gt'
        (c := -Complex.exp (π * σ * (1 : ℝ) * Complex.I)) _ hx
      intro y hy
      simp [d.isSymmetricTransition.eq_one hy.le]

private theorem integrable_of_continuous_vanish_outside {f : ℝ → ℂ}
    (hf : Continuous f) {a b : ℝ} (h1 : ∀ x : ℝ, x < a → f x = 0)
    (h2 : ∀ x : ℝ, b < x → f x = 0) : Integrable f volume := by
  apply hf.integrable_of_hasCompactSupport
  apply IsCompact.of_isClosed_subset (s := Set.Icc a b) isCompact_Icc isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx0 : f x ≠ 0 := hx
  constructor
  · by_contra h
    exact hx0 (h1 x (lt_of_not_ge h))
  · by_contra h
    exact hx0 (h2 x (lt_of_not_ge h))

private theorem integrable_inv_mul_comp_sub_div {f : ℝ → ℂ}
    (hf : Continuous f) (h1 : ∀ x : ℝ, x < -1 → f x = 0)
    (h2 : ∀ x : ℝ, 1 < x → f x = 0) {h : ℝ} (hh : 0 < h) (A : ℝ) :
    Integrable (fun x ↦ (h : ℂ)⁻¹ * f ((x - A) / h)) volume := by
  apply integrable_of_continuous_vanish_outside (a := A - h) (b := A + h)
  · exact continuous_const.mul (hf.comp (by fun_prop))
  · intro x hx
    have hlt : (x - A) / h < -1 := by
      rw [div_lt_iff₀ hh]
      linarith
    simp [h1 _ hlt]
  · intro x hx
    have hgt : 1 < (x - A) / h := by
      rw [lt_div_iff₀ hh]
      linarith
    simp [h2 _ hgt]

private theorem integrable_exp_smul {g : ℝ → ℂ} (hg : Integrable g volume) (ξ : ℝ) :
    Integrable (fun v ↦ Complex.exp ((-2 * π * v * ξ : ℝ) * Complex.I) • g v) volume := by
  have hcont : Continuous (fun v : ℝ ↦
      Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have hmul : Integrable (fun v : ℝ ↦
      Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * Complex.I) * g v) volume :=
    hg.bdd_mul hcont.aestronglyMeasurable
      (ae_of_all _ fun v ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  exact hmul.congr (ae_of_all _ fun v ↦ by simp [smul_eq_mul])

private theorem windowPlus_eq_profiles' :
    (fun j ↦ (d.windowPlus j : ℂ)) = fun j ↦
      (fun x ↦ (Real.sin (π / 2 * d.G x) : ℂ)) (j / d.width) *
        (fun x ↦ (Real.cos (π / 2 * d.G x) : ℂ)) ((j - 2 * (d.a : ℝ)) / d.width) := by
  funext j
  simp only [windowPlus, angle, Complex.ofReal_mul]

private theorem windowMinus_eq_profiles' :
    (fun j ↦ (d.windowMinus j : ℂ)) = fun j ↦
      (fun x ↦ (Real.sin (π / 2 * d.G x) : ℂ)) ((j + 2 * (d.a : ℝ)) / d.width) *
        (fun x ↦ (Real.cos (π / 2 * d.G x) : ℂ)) (j / d.width) := by
  funext j
  simp only [windowMinus, windowPlus, angle, Complex.ofReal_mul]
  congr 2
  ring_nf

private theorem windowDetail_eq_profiles' :
    d.windowDetail = fun q ↦
      (fun x ↦ -Complex.exp (π * ((-1 : ℝ) ^ (d.shift + 1)) * d.G x * Complex.I) *
        Real.sin (π / 2 * d.G x)) ((q + (d.shift : ℝ)) / d.width) *
      (fun x ↦ Complex.exp (π * ((-1 : ℝ) ^ (d.shift + 1)) * d.G x * Complex.I) *
        Real.cos (π / 2 * d.G x)) ((q - (d.shift : ℝ)) / d.width) := by
  funext q
  simp only [windowDetail, detailPhase, angle]
  congr 1 <;> congr 1 <;> push_cast <;> ring

private theorem differentiable_affine_comp {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (A h : ℝ) : Differentiable ℝ (fun x ↦ f ((x - A) / h)) :=
  fun x ↦ (hf _).comp x (by fun_prop)

private theorem differentiable_windowPlus (hG : ContDiff ℝ ∞ d.G) :
    Differentiable ℝ (fun j ↦ (d.windowPlus j : ℂ)) := by
  rw [d.windowPlus_eq_profiles']
  have hs := (contDiff_sin_lambda hG).differentiable (by norm_num)
  have hc := (contDiff_cos_lambda hG).differentiable (by norm_num)
  apply Differentiable.mul
  · simpa using differentiable_affine_comp hs 0 d.width
  · exact differentiable_affine_comp hc _ _

private theorem differentiable_windowMinus (hG : ContDiff ℝ ∞ d.G) :
    Differentiable ℝ (fun j ↦ (d.windowMinus j : ℂ)) := by
  rw [d.windowMinus_eq_profiles']
  have hs := (contDiff_sin_lambda hG).differentiable (by norm_num)
  have hc := (contDiff_cos_lambda hG).differentiable (by norm_num)
  apply Differentiable.mul
  · simpa using differentiable_affine_comp hs (-(2 * (d.a : ℝ))) d.width
  · simpa using differentiable_affine_comp hc 0 d.width

private theorem differentiable_windowDetail (hG : ContDiff ℝ ∞ d.G) :
    Differentiable ℝ d.windowDetail := by
  rw [d.windowDetail_eq_profiles']
  have h2 := (contDiff_exp2_lambda (σ := (-1 : ℝ) ^ (d.shift + 1)) hG).differentiable
    (by norm_num)
  have he := (contDiff_exp_lambda (σ := (-1 : ℝ) ^ (d.shift + 1)) hG).differentiable
    (by norm_num)
  apply Differentiable.mul
  · simpa using differentiable_affine_comp h2 (-((d.shift : ℝ))) d.width
  · simpa using differentiable_affine_comp he (d.shift : ℝ) d.width

private theorem norm_fourier_le_of_deriv_form {s₀ F κ : ℝ}
    (hG : GevreyFourierBound d.G s₀ F κ) {W : ℝ → ℂ}
    (hWint : Integrable W volume) (hWdiff : Differentiable ℝ W)
    {f₁ f₂ : ℝ → ℂ} {A₁ A₂ : ℝ}
    (hf₁ : f₁ ∈ transitionProfiles d.G ((-1 : ℝ) ^ (d.shift + 1)))
    (hf₂ : f₂ ∈ transitionProfiles d.G ((-1 : ℝ) ^ (d.shift + 1)))
    (hderiv : deriv W = fun x ↦ (d.width : ℂ)⁻¹ * f₁ ((x - A₁) / d.width) +
      (d.width : ℂ)⁻¹ * f₂ ((x - A₂) / d.width))
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 W ξ‖ ≤ F / (π * |ξ|) * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀)) := by
  obtain ⟨hc1, hv1, hh1⟩ := d.continuous_and_vanish_of_mem_transitionProfiles hG.1 hf₁
  obtain ⟨hc2, hv2, hh2⟩ := d.continuous_and_vanish_of_mem_transitionProfiles hG.1 hf₂
  have hg1 : Integrable (fun x ↦ (d.width : ℂ)⁻¹ * f₁ ((x - A₁) / d.width)) volume :=
    integrable_inv_mul_comp_sub_div hc1 hv1 hh1 d.width_pos A₁
  have hg2 : Integrable (fun x ↦ (d.width : ℂ)⁻¹ * f₂ ((x - A₂) / d.width)) volume :=
    integrable_inv_mul_comp_sub_div hc2 hv2 hh2 d.width_pos A₂
  have hderivInt : Integrable (deriv W) volume := by
    rw [hderiv]
    exact hg1.add hg2
  have hfd := Real.fourier_deriv hWint hWdiff hderivInt
  have hfdξ := congrFun hfd ξ
  have hsum : 𝓕 (deriv W) ξ =
      𝓕 (fun x ↦ (d.width : ℂ)⁻¹ * f₁ ((x - A₁) / d.width)) ξ +
        𝓕 (fun x ↦ (d.width : ℂ)⁻¹ * f₂ ((x - A₂) / d.width)) ξ := by
    rw [hderiv, Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_add (integrable_exp_smul hg1 ξ) (integrable_exp_smul hg2 ξ)]
    apply integral_congr_ae
    filter_upwards with v
    simp only [smul_eq_mul, mul_add]
  have habs : |d.width * ξ| = d.width * |ξ| := by
    rw [abs_mul, abs_of_pos d.width_pos]
  have hbound1 : ‖𝓕 (fun x ↦ (d.width : ℂ)⁻¹ * f₁ ((x - A₁) / d.width)) ξ‖ ≤
      F * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀)) := by
    rw [Real.fourier_inv_mul_comp_sub_div f₁ d.width_pos A₁ ξ, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have hb := hG.2 _ (neg_one_pow_mem _) f₁ hf₁ (d.width * ξ)
    rwa [habs] at hb
  have hbound2 : ‖𝓕 (fun x ↦ (d.width : ℂ)⁻¹ * f₂ ((x - A₂) / d.width)) ξ‖ ≤
      F * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀)) := by
    rw [Real.fourier_inv_mul_comp_sub_div f₂ d.width_pos A₂ ξ, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have hb := hG.2 _ (neg_one_pow_mem _) f₂ hf₂ (d.width * ξ)
    rwa [habs] at hb
  have hderivBound : ‖𝓕 (deriv W) ξ‖ ≤
      2 * (F * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀))) := by
    have hle := (norm_add_le _ _).trans (add_le_add hbound1 hbound2)
    rw [hsum]
    simpa [two_mul] using hle
  have hnorm : ‖𝓕 (deriv W) ξ‖ = (2 * π * |ξ|) * ‖𝓕 W ξ‖ := by
    rw [hfdξ, norm_smul]
    congr 1
    simp [mul_assoc, abs_of_pos Real.pi_pos]
  have hπξ : 0 < π * |ξ| := mul_pos Real.pi_pos (abs_pos.mpr hξ)
  have key : (π * |ξ|) * ‖𝓕 W ξ‖ ≤
      F * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀)) := by
    have h' := mul_le_mul_of_nonneg_left (hnorm ▸ hderivBound)
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
    calc (π * |ξ|) * ‖𝓕 W ξ‖ = 2⁻¹ * ((2 * π * |ξ|) * ‖𝓕 W ξ‖) := by ring
      _ ≤ 2⁻¹ * (2 * (F * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀)))) := h'
      _ = F * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀)) := by ring
  calc ‖𝓕 W ξ‖ = ((π * |ξ|) * ‖𝓕 W ξ‖) / (π * |ξ|) :=
        (mul_div_cancel_left₀ _ hπξ.ne').symm
    _ ≤ (F * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀))) / (π * |ξ|) := by
        rw [div_le_div_iff₀ hπξ hπξ]
        exact mul_le_mul_of_nonneg_right key hπξ.le
    _ = F / (π * |ξ|) * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀)) :=
        (div_mul_eq_mul_div _ _ _).symm

/-- Fourier bound for the positive coarse window, for `ξ ≠ 0`.
Step `⟨1⟩11` of the Lamport proof of `ratio-bank-decay`.
`module: ratio-bank-decay.decay` -/
theorem norm_fourier_windowPlus_le {s₀ F κ : ℝ}
    (hG : GevreyFourierBound d.G s₀ F κ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 (fun j ↦ (d.windowPlus j : ℂ)) ξ‖ ≤
      F / (π * |ξ|) * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀)) := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hform⟩ := d.exists_deriv_windowPlus_profiles hG.1
  apply d.norm_fourier_le_of_deriv_form (A₁ := 0) (A₂ := 2 * (d.a : ℝ)) hG
    (d.integrable_windowPlus hG.1.continuous.measurable)
    (d.differentiable_windowPlus hG.1) hf₁ hf₂ _ hξ
  funext x
  rw [hform x]
  simp

/-- Fourier bound for the negative coarse window, for `ξ ≠ 0`.
Step `⟨1⟩11` of the Lamport proof of `ratio-bank-decay`.
`module: ratio-bank-decay.decay` -/
theorem norm_fourier_windowMinus_le {s₀ F κ : ℝ}
    (hG : GevreyFourierBound d.G s₀ F κ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 (fun j ↦ (d.windowMinus j : ℂ)) ξ‖ ≤
      F / (π * |ξ|) * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀)) := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hform⟩ := d.exists_deriv_windowMinus_profiles hG.1
  apply d.norm_fourier_le_of_deriv_form (A₁ := -(2 * (d.a : ℝ))) (A₂ := 0) hG
    (d.integrable_windowMinus hG.1.continuous.measurable)
    (d.differentiable_windowMinus hG.1) hf₁ hf₂ _ hξ
  funext x
  rw [hform x]
  simp [sub_neg_eq_add]

/-- Fourier bound for the detail window, for `ξ ≠ 0`. Step `⟨1⟩11` of the
Lamport proof of `ratio-bank-decay`. `module: ratio-bank-decay.decay` -/
theorem norm_fourier_windowDetail_le {s₀ F κ : ℝ}
    (hG : GevreyFourierBound d.G s₀ F κ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 d.windowDetail ξ‖ ≤
      F / (π * |ξ|) * Real.exp (-κ * (d.width * |ξ|) ^ (1 / s₀)) := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hform⟩ := d.exists_deriv_windowDetail_profiles hG.1
  apply d.norm_fourier_le_of_deriv_form (A₁ := -((d.shift : ℝ))) (A₂ := (d.shift : ℝ)) hG
    (d.integrable_windowDetail hG.1.continuous.measurable)
    (d.differentiable_windowDetail hG.1) hf₁ hf₂ _ hξ
  funext x
  rw [hform x]
  simp [sub_neg_eq_add]

end CftAnyons.RatioBank
