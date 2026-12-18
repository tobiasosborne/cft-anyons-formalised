/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.GevreyFourierBound
public import CftAnyons.Results.Modes.BankLayout
public import CftAnyons.Results.Modes.RatioBankKernel
public import CftAnyons.Results.Modes.RatioBankLine
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! # Stretched exponential decay of the line kernel

The line kernel of a ratio bank whose transition satisfies the Gevrey Fourier
bound decays like `C * exp (-c * |y - z| ^ (1 / s₀))`, with constants depending
only on `s₀, F, κ, δ, Cr` on a compact ratio range `1 + δ ≤ b / a ≤ Cr`.
`module: ratio-bank-decay.decay` -/

@[expose] public section

open scoped Real ContDiff FourierTransform Topology
open Filter MeasureTheory Set

namespace CftAnyons.RatioBank

variable (d : RatioBank)

/-- The sine profile of a transition, as a complex-valued function.
`db: transition-profiles` -/
private noncomputable def sinProf (G : ℝ → ℝ) (x : ℝ) : ℂ :=
  (Real.sin (π / 2 * G x) : ℂ)

/-- The cosine profile of a transition, as a complex-valued function.
`db: transition-profiles` -/
private noncomputable def cosProf (G : ℝ → ℝ) (x : ℝ) : ℂ :=
  (Real.cos (π / 2 * G x) : ℂ)

/-- The upper detail profile of a transition at sign `σ`.
`db: transition-profiles` -/
private noncomputable def expProf (G : ℝ → ℝ) (σ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (π * σ * G x * Complex.I) * Real.cos (π / 2 * G x)

/-- The lower detail profile of a transition at sign `σ`.
`db: transition-profiles` -/
private noncomputable def expProf2 (G : ℝ → ℝ) (σ : ℝ) (x : ℝ) : ℂ :=
  -Complex.exp (π * σ * G x * Complex.I) * Real.sin (π / 2 * G x)

/-- The bank sign `s_D = (-1) ^ (D + 1)`. `db: ratio-bank-data` -/
private noncomputable def bankSign (d : RatioBank) : ℝ := (-1) ^ (d.shift + 1)

private theorem bankSign_mem (d : RatioBank) : d.bankSign ∈ ({1, -1} : Set ℝ) := by
  unfold bankSign
  rcases Nat.even_or_odd (d.shift + 1) with h | h
  · left
    exact Even.neg_one_pow (α := ℝ) h
  · right
    exact Odd.neg_one_pow (α := ℝ) h

private theorem contDiff_sinProf {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (sinProf G) := by
  have hreal : ContDiff ℝ ∞ (fun x ↦ Real.sin (π / 2 * G x)) :=
    Real.contDiff_sin.comp (contDiff_const.mul hG)
  unfold sinProf
  simpa only [Complex.ofRealCLM_apply, Function.comp_def] using
    Complex.ofRealCLM.contDiff.comp hreal

private theorem contDiff_cosProf {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (cosProf G) := by
  have hreal : ContDiff ℝ ∞ (fun x ↦ Real.cos (π / 2 * G x)) :=
    Real.contDiff_cos.comp (contDiff_const.mul hG)
  unfold cosProf
  simpa only [Complex.ofRealCLM_apply, Function.comp_def] using
    Complex.ofRealCLM.contDiff.comp hreal

private theorem contDiff_exp_arg {G : ℝ → ℝ} {σ : ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x ↦ π * σ * G x * Complex.I) := by
  have hreal : ContDiff ℝ ∞ (fun x ↦ ((π * σ * G x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul contDiff_const).mul hG)
  have heq : (fun x ↦ (π : ℂ) * σ * G x * Complex.I) =
      (fun x ↦ ((π * σ * G x : ℝ) : ℂ) * Complex.I) := by
    funext x
    push_cast
    ring
  rw [heq]
  exact hreal.mul contDiff_const

private theorem contDiff_expProf {G : ℝ → ℝ} {σ : ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (expProf G σ) :=
  (Complex.contDiff_exp.comp (contDiff_exp_arg hG)).mul (contDiff_cosProf hG)

private theorem contDiff_expProf2 {G : ℝ → ℝ} {σ : ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (expProf2 G σ) :=
  ((Complex.contDiff_exp.comp (contDiff_exp_arg hG)).neg).mul (contDiff_sinProf hG)

private theorem sinProf_of_le {G : ℝ → ℝ} (hG : IsSymmetricTransition G)
    {x : ℝ} (hx : x ≤ -1) : sinProf G x = 0 := by
  simp [sinProf, hG.eq_zero hx]

private theorem sinProf_of_ge {G : ℝ → ℝ} (hG : IsSymmetricTransition G)
    {x : ℝ} (hx : 1 ≤ x) : sinProf G x = 1 := by
  simp [sinProf, hG.eq_one hx]

private theorem cosProf_of_le {G : ℝ → ℝ} (hG : IsSymmetricTransition G)
    {x : ℝ} (hx : x ≤ -1) : cosProf G x = 1 := by
  simp [cosProf, hG.eq_zero hx]

private theorem cosProf_of_ge {G : ℝ → ℝ} (hG : IsSymmetricTransition G)
    {x : ℝ} (hx : 1 ≤ x) : cosProf G x = 0 := by
  simp [cosProf, hG.eq_one hx]

private theorem expProf_of_le {G : ℝ → ℝ} (hG : IsSymmetricTransition G) (σ : ℝ)
    {x : ℝ} (hx : x ≤ -1) : expProf G σ x = 1 := by
  simp [expProf, hG.eq_zero hx]

private theorem expProf2_of_ge {G : ℝ → ℝ} (hG : IsSymmetricTransition G) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : 1 ≤ x) : expProf2 G σ x = 1 := by
  have hexp : Complex.exp (π * σ * (1 : ℝ) * Complex.I) = -1 := by
    have e1 : (π * σ * (1 : ℝ) * Complex.I) = ((π * σ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e1, Complex.exp_ofReal_mul_I]
    rcases hσ with h | h <;> simp [h]
  unfold expProf2
  rw [hG.eq_one hx, hexp]
  simp

private theorem deriv_eq_zero_of_forall_lt {f : ℝ → ℂ} {c : ℂ}
    (h : ∀ y : ℝ, y < -1 → f y = c) {x : ℝ} (hx : x < -1) : deriv f x = 0 := by
  have hev : f =ᶠ[𝓝 x] (fun _ ↦ c) :=
    eventuallyEq_of_mem (Iio_mem_nhds hx) (fun y hy ↦ h y hy)
  rw [hev.deriv_eq, deriv_const]

private theorem deriv_eq_zero_of_forall_gt {f : ℝ → ℂ} {c : ℂ}
    (h : ∀ y : ℝ, 1 < y → f y = c) {x : ℝ} (hx : 1 < x) : deriv f x = 0 := by
  have hev : f =ᶠ[𝓝 x] (fun _ ↦ c) :=
    eventuallyEq_of_mem (Ioi_mem_nhds hx) (fun y hy ↦ h y hy)
  rw [hev.deriv_eq, deriv_const]

private theorem deriv_sinProf_of_gt {G : ℝ → ℝ} (hG : IsSymmetricTransition G)
    {x : ℝ} (hx : 1 < x) : deriv (sinProf G) x = 0 :=
  deriv_eq_zero_of_forall_gt (fun _y hy ↦ sinProf_of_ge hG hy.le) hx

private theorem deriv_cosProf_of_lt {G : ℝ → ℝ} (hG : IsSymmetricTransition G)
    {x : ℝ} (hx : x < -1) : deriv (cosProf G) x = 0 :=
  deriv_eq_zero_of_forall_lt (fun _y hy ↦ cosProf_of_le hG hy.le) hx

private theorem deriv_expProf_of_lt {G : ℝ → ℝ} (hG : IsSymmetricTransition G)
    (σ : ℝ) {x : ℝ} (hx : x < -1) : deriv (expProf G σ) x = 0 :=
  deriv_eq_zero_of_forall_lt (fun _y hy ↦ expProf_of_le hG σ hy.le) hx

private theorem deriv_expProf2_of_gt {G : ℝ → ℝ} (hG : IsSymmetricTransition G)
    (σ : ℝ) {x : ℝ} (hx : 1 < x) : deriv (expProf2 G σ) x = 0 := by
  apply deriv_eq_zero_of_forall_gt (c :=
    -Complex.exp (π * σ * (1 : ℝ) * Complex.I) * Real.sin (π / 2 * (1 : ℝ))) _ hx
  intro y hy
  simp [expProf2, hG.eq_one hy.le]

private theorem deriv_affine_comp {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (a h x : ℝ) :
    deriv (fun y ↦ f ((y - a) / h)) x = (h : ℂ)⁻¹ * deriv f ((x - a) / h) := by
  have hinner : DifferentiableAt ℝ (fun y : ℝ ↦ (y - a) / h) x := by fun_prop
  have e := deriv.scomp x (hf ((x - a) / h)) hinner
  simp only [Function.comp_def] at e
  rw [e]
  have h1 : deriv (fun y : ℝ ↦ (y - a) / h) x = h⁻¹ := by simp [deriv_div_const]
  rw [h1]
  simp [mul_comm]

/-- Derivative of a two-factor window whose transition intervals are disjoint:
each undifferentiated factor is `1` wherever the paired derivative can be
nonzero. This is the common argument of steps `⟨1⟩5`–`⟨1⟩7` of the Lamport
proof of `ratio-bank-decay`. -/
private theorem deriv_window_prod {P Q : ℝ → ℂ} (hP : Differentiable ℝ P)
    (hQ : Differentiable ℝ Q) {h A B : ℝ} (hh : 0 < h) (hsep : 2 * h < B - A)
    (hQ1 : ∀ x : ℝ, x ≤ -1 → Q x = 1) (hP' : ∀ x : ℝ, 1 < x → deriv P x = 0)
    (hP1 : ∀ x : ℝ, 1 ≤ x → P x = 1) (hQ' : ∀ x : ℝ, x < -1 → deriv Q x = 0)
    (x : ℝ) :
    deriv (fun y ↦ P ((y - A) / h) * Q ((y - B) / h)) x =
      (h : ℂ)⁻¹ * deriv P ((x - A) / h) + (h : ℂ)⁻¹ * deriv Q ((x - B) / h) := by
  have hdP : DifferentiableAt ℝ (fun y ↦ P ((y - A) / h)) x :=
    (hP _).comp x (by fun_prop)
  have hdQ : DifferentiableAt ℝ (fun y ↦ Q ((y - B) / h)) x :=
    (hQ _).comp x (by fun_prop)
  have hmul := (hdP.hasDerivAt.mul hdQ.hasDerivAt).deriv
  change deriv ((fun y ↦ P ((y - A) / h)) * (fun y ↦ Q ((y - B) / h))) x = _
  rw [hmul, deriv_affine_comp hP A h x, deriv_affine_comp hQ B h x]
  have ht1 : (h : ℂ)⁻¹ * deriv P ((x - A) / h) * Q ((x - B) / h) =
      (h : ℂ)⁻¹ * deriv P ((x - A) / h) := by
    by_cases hq : (x - B) / h ≤ -1
    · rw [hQ1 _ hq, mul_one]
    · have hxB : -h < x - B := by
        have := (lt_div_iff₀ hh).mp (lt_of_not_ge hq)
        linarith
      have hxA : 1 < (x - A) / h := by
        rw [lt_div_iff₀ hh]
        linarith
      rw [hP' _ hxA]
      simp
  have ht2 : P ((x - A) / h) * ((h : ℂ)⁻¹ * deriv Q ((x - B) / h)) =
      (h : ℂ)⁻¹ * deriv Q ((x - B) / h) := by
    by_cases hp : 1 ≤ (x - A) / h
    · rw [hP1 _ hp, one_mul]
    · have hxA : x - A < h := by
        have := (div_lt_iff₀ hh).mp (lt_of_not_ge hp)
        linarith
      have hxB : (x - B) / h < -1 := by
        rw [div_lt_iff₀ hh]
        linarith
      rw [hQ' _ hxB]
      simp
  rw [ht1, ht2]

private theorem differentiable_of_contDiff {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) :
    Differentiable ℝ f :=
  h.differentiable (by norm_num)

private theorem deriv_sinProf_mem (G : ℝ → ℝ) (σ : ℝ) :
    deriv (sinProf G) ∈ transitionProfiles G σ := by
  left
  rfl

private theorem deriv_cosProf_mem (G : ℝ → ℝ) (σ : ℝ) :
    deriv (cosProf G) ∈ transitionProfiles G σ := by
  right
  left
  rfl

private theorem deriv_expProf_mem (G : ℝ → ℝ) (σ : ℝ) :
    deriv (expProf G σ) ∈ transitionProfiles G σ := by
  right
  right
  left
  rfl

private theorem deriv_expProf2_mem (G : ℝ → ℝ) (σ : ℝ) :
    deriv (expProf2 G σ) ∈ transitionProfiles G σ := by
  right
  right
  right
  rfl

private theorem windowPlus_eq_profiles :
    (fun j ↦ (d.windowPlus j : ℂ)) =
      fun j ↦ sinProf d.G (j / d.width) * cosProf d.G ((j - 2 * (d.a : ℝ)) / d.width) := by
  funext j
  simp only [windowPlus, sinProf, cosProf, angle, Complex.ofReal_mul]

private theorem windowMinus_eq_profiles :
    (fun j ↦ (d.windowMinus j : ℂ)) =
      fun j ↦ sinProf d.G ((j + 2 * (d.a : ℝ)) / d.width) *
        cosProf d.G (j / d.width) := by
  funext j
  simp only [windowMinus, windowPlus, sinProf, cosProf, angle, Complex.ofReal_mul]
  congr 2
  ring_nf

private theorem windowDetail_eq_profiles :
    d.windowDetail =
      fun q ↦ expProf2 d.G d.bankSign ((q + (d.shift : ℝ)) / d.width) *
        expProf d.G d.bankSign ((q - (d.shift : ℝ)) / d.width) := by
  funext q
  simp only [windowDetail, expProf2, expProf, bankSign, detailPhase, angle]
  congr 1 <;> congr 1 <;> push_cast <;> ring

private theorem deriv_windowPlus (hG : ContDiff ℝ ∞ d.G) (j : ℝ) :
    deriv (fun j ↦ (d.windowPlus j : ℂ)) j =
      (d.width : ℂ)⁻¹ * deriv (sinProf d.G) (j / d.width) +
        (d.width : ℂ)⁻¹ * deriv (cosProf d.G) ((j - 2 * (d.a : ℝ)) / d.width) := by
  have hwa : d.width < (d.a : ℝ) := by
    have ha : (0 : ℝ) < d.a := by exact_mod_cast NeZero.pos d.a
    linarith [d.width_lt_a]
  have h := deriv_window_prod (differentiable_of_contDiff (contDiff_sinProf hG))
    (differentiable_of_contDiff (contDiff_cosProf hG)) d.width_pos
    (A := 0) (B := 2 * (d.a : ℝ)) (by linarith)
    (fun x hx ↦ cosProf_of_le d.isSymmetricTransition hx)
    (fun x hx ↦ deriv_sinProf_of_gt d.isSymmetricTransition hx)
    (fun x hx ↦ sinProf_of_ge d.isSymmetricTransition hx)
    (fun x hx ↦ deriv_cosProf_of_lt d.isSymmetricTransition hx) j
  rw [d.windowPlus_eq_profiles]
  simpa only [sub_zero] using h

private theorem deriv_windowMinus (hG : ContDiff ℝ ∞ d.G) (j : ℝ) :
    deriv (fun j ↦ (d.windowMinus j : ℂ)) j =
      (d.width : ℂ)⁻¹ * deriv (sinProf d.G) ((j + 2 * (d.a : ℝ)) / d.width) +
        (d.width : ℂ)⁻¹ * deriv (cosProf d.G) (j / d.width) := by
  have hwa : d.width < (d.a : ℝ) := by
    have ha : (0 : ℝ) < d.a := by exact_mod_cast NeZero.pos d.a
    linarith [d.width_lt_a]
  have h := deriv_window_prod (differentiable_of_contDiff (contDiff_sinProf hG))
    (differentiable_of_contDiff (contDiff_cosProf hG)) d.width_pos
    (A := -(2 * (d.a : ℝ))) (B := 0) (by linarith)
    (fun x hx ↦ cosProf_of_le d.isSymmetricTransition hx)
    (fun x hx ↦ deriv_sinProf_of_gt d.isSymmetricTransition hx)
    (fun x hx ↦ sinProf_of_ge d.isSymmetricTransition hx)
    (fun x hx ↦ deriv_cosProf_of_lt d.isSymmetricTransition hx) j
  rw [d.windowMinus_eq_profiles]
  have e1 : ∀ y : ℝ, (y - -(2 * (d.a : ℝ))) / d.width = (y + 2 * (d.a : ℝ)) / d.width := by
    intro y
    ring_nf
  simp only [e1, sub_zero] at h
  exact h

private theorem deriv_windowDetail (hG : ContDiff ℝ ∞ d.G) (q : ℝ) :
    deriv d.windowDetail q =
      (d.width : ℂ)⁻¹ * deriv (expProf2 d.G d.bankSign) ((q + (d.shift : ℝ)) / d.width) +
        (d.width : ℂ)⁻¹ * deriv (expProf d.G d.bankSign) ((q - (d.shift : ℝ)) / d.width) := by
  have hwD : d.width < (d.shift : ℝ) := by
    have hD : (0 : ℝ) < d.shift := by exact_mod_cast NeZero.pos d.shift
    linarith [d.width_lt_shift]
  have hσ : d.bankSign = 1 ∨ d.bankSign = -1 := by
    have := d.bankSign_mem
    simpa using this
  have h := deriv_window_prod
    (differentiable_of_contDiff (contDiff_expProf2 (σ := d.bankSign) hG))
    (differentiable_of_contDiff (contDiff_expProf (σ := d.bankSign) hG)) d.width_pos
    (A := -((d.shift : ℝ))) (B := (d.shift : ℝ)) (by linarith)
    (fun x hx ↦ expProf_of_le d.isSymmetricTransition d.bankSign hx)
    (fun x hx ↦ deriv_expProf2_of_gt d.isSymmetricTransition d.bankSign hx)
    (fun x hx ↦ expProf2_of_ge d.isSymmetricTransition hσ hx)
    (fun x hx ↦ deriv_expProf_of_lt d.isSymmetricTransition d.bankSign hx) q
  rw [d.windowDetail_eq_profiles]
  have e1 : ∀ y : ℝ, (y - -((d.shift : ℝ))) / d.width = (y + (d.shift : ℝ)) / d.width := by
    intro y
    ring_nf
  simp only [e1] at h
  exact h

/-- The derivative of the positive coarse window is a sum of two rescaled
profile derivatives at the bank sign. Step `⟨1⟩5` of the Lamport proof of
`ratio-bank-decay`. `module: ratio-bank-decay.decay` -/
theorem exists_deriv_windowPlus_profiles (hG : ContDiff ℝ ∞ d.G) :
    ∃ f₁ ∈ transitionProfiles d.G ((-1 : ℝ) ^ (d.shift + 1)),
      ∃ f₂ ∈ transitionProfiles d.G ((-1 : ℝ) ^ (d.shift + 1)),
        ∀ j : ℝ, deriv (fun j ↦ (d.windowPlus j : ℂ)) j =
          (d.width : ℂ)⁻¹ * f₁ (j / d.width) +
            (d.width : ℂ)⁻¹ * f₂ ((j - 2 * (d.a : ℝ)) / d.width) :=
  ⟨deriv (sinProf d.G), deriv_sinProf_mem _ _, deriv (cosProf d.G),
    deriv_cosProf_mem _ _, fun j ↦ d.deriv_windowPlus hG j⟩

/-- The derivative of the negative coarse window is a sum of two rescaled
profile derivatives at the bank sign. Step `⟨1⟩6` of the Lamport proof of
`ratio-bank-decay`. `module: ratio-bank-decay.decay` -/
theorem exists_deriv_windowMinus_profiles (hG : ContDiff ℝ ∞ d.G) :
    ∃ f₁ ∈ transitionProfiles d.G ((-1 : ℝ) ^ (d.shift + 1)),
      ∃ f₂ ∈ transitionProfiles d.G ((-1 : ℝ) ^ (d.shift + 1)),
        ∀ j : ℝ, deriv (fun j ↦ (d.windowMinus j : ℂ)) j =
          (d.width : ℂ)⁻¹ * f₁ ((j + 2 * (d.a : ℝ)) / d.width) +
            (d.width : ℂ)⁻¹ * f₂ (j / d.width) :=
  ⟨deriv (sinProf d.G), deriv_sinProf_mem _ _, deriv (cosProf d.G),
    deriv_cosProf_mem _ _, fun j ↦ d.deriv_windowMinus hG j⟩

/-- The derivative of the detail window is a sum of two rescaled profile
derivatives at the bank sign. Step `⟨1⟩7` of the Lamport proof of
`ratio-bank-decay`. `module: ratio-bank-decay.decay` -/
theorem exists_deriv_windowDetail_profiles (hG : ContDiff ℝ ∞ d.G) :
    ∃ f₁ ∈ transitionProfiles d.G ((-1 : ℝ) ^ (d.shift + 1)),
      ∃ f₂ ∈ transitionProfiles d.G ((-1 : ℝ) ^ (d.shift + 1)),
        ∀ q : ℝ, deriv d.windowDetail q =
          (d.width : ℂ)⁻¹ * f₁ ((q + (d.shift : ℝ)) / d.width) +
            (d.width : ℂ)⁻¹ * f₂ ((q - (d.shift : ℝ)) / d.width) :=
  ⟨deriv (expProf2 d.G d.bankSign), deriv_expProf2_mem _ _,
    deriv (expProf d.G d.bankSign), deriv_expProf_mem _ _,
    fun q ↦ d.deriv_windowDetail hG q⟩

end CftAnyons.RatioBank
