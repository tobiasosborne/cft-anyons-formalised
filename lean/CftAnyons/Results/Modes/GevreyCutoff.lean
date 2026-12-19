/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.GevreyFourierBound
public import CftAnyons.ForMathlib.FactorialDecay
public import CftAnyons.ForMathlib.IteratedDeriv
public import CftAnyons.Results.Modes.GevreyProfiles
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! # Stretched exponential Fourier decay for Gevrey functions -/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Real Topology

namespace CftAnyons

private theorem norm_iteratedDeriv_le_of_gevreyNorm {s R : ℝ} (hR : 0 < R) (J : Set ℝ)
    {f : ℝ → ℂ} (hfin : gevreyNorm s R J f ≠ ⊤) (n : ℕ) {x : ℝ} (hx : x ∈ J) :
    ‖iteratedDeriv n f x‖ ≤ (gevreyNorm s R J f).toReal * (n.factorial : ℝ) ^ s / R ^ n := by
  let w : ℝ := R ^ n / (n.factorial : ℝ) ^ s
  have hw : 0 < w := by dsimp [w]; positivity
  have hterm : ENNReal.ofReal w * ‖iteratedDeriv n f x‖ₑ ≤ gevreyNorm s R J f :=
    (mul_le_mul_right (le_iSup₂ (f := fun x _ ↦ ‖iteratedDeriv n f x‖ₑ) x hx) _).trans
      (le_tsum (fun k : ℕ ↦ ENNReal.ofReal (R ^ k / (k.factorial : ℝ) ^ s) *
        ⨆ t ∈ J, ‖iteratedDeriv k f t‖ₑ) n)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hw.le, ENNReal.ofReal_le_iff_le_toReal hfin] at hterm
  dsimp [w] at hterm
  rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < (n.factorial : ℝ) ^ s by positivity)] at hterm
  exact (le_div_iff₀ (pow_pos hR n)).mpr (by simpa only [mul_comm (R ^ n)] using hterm)

private theorem norm_fourier_le_two_mul_of_support {f : ℝ → ℂ} {M : ℝ}
    (hsupp : support f ⊆ Icc (-1) 1) (hM : ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x‖ ≤ M) (η : ℝ) :
    ‖𝓕 f η‖ ≤ 2 * M := by
  have hrestrict : (∫ x, ‖f x‖) = ∫ x in Icc (-1 : ℝ) 1, ‖f x‖ := by
    rw [← setIntegral_univ]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) ?_
    intro x hx
    simp [notMem_support.mp (fun h ↦ hx.2 (hsupp h))]
  have hvol : volume (Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by rw [Real.volume_Icc]; norm_num
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun x ↦ ‖f x‖) (by rw [hvol]; exact ENNReal.ofReal_lt_top)
    (fun x hx ↦ by simpa using hM x hx)
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _),
    Measure.real, hvol, ENNReal.toReal_ofReal (by norm_num)] at h
  calc
    ‖𝓕 f η‖ ≤ ∫ x, ‖f x‖ := Real.norm_fourier_le_integral_norm f η
    _ = _ := hrestrict
    _ ≤ M * 2 := h
    _ = _ := mul_comm ..

/-- A smooth function supported on `[-1,1]` with finite Gevrey norm has stretched
exponential Fourier decay with the indicated constants. `module: gevrey-cutoff.fourier` -/
theorem norm_fourier_le_of_gevreyNorm {s R : ℝ} (hs : 1 ≤ s) (hR : 0 < R) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hsupp : ∀ x, 1 < |x| → f x = 0)
    (hfin : gevreyNorm s R (Set.Icc (-1) 1) f ≠ ⊤) (η : ℝ) :
    ‖𝓕 f η‖ ≤ 2 * Real.exp s * (gevreyNorm s R (Set.Icc (-1) 1) f).toReal *
      Real.exp (-(s / Real.exp 1) * (2 * π * R) ^ (1 / s) * |η| ^ (1 / s)) := by
  let A := (gevreyNorm s R (Set.Icc (-1) 1) f).toReal
  let m := 2 * π * R * |η|
  have hsupp' : tsupport f ⊆ Icc (-1) 1 := isClosed_Icc.closure_subset_iff.mpr fun x hx ↦ by
    by_contra h
    exact hx (hsupp x (lt_of_not_ge (fun h' ↦ h (abs_le.mp h'))))
  have hts (n : ℕ) : tsupport (iteratedDeriv n f) ⊆ Icc (-1) 1 :=
    (tsupport_iteratedDeriv_subset n).trans hsupp'
  have hint (n : ℕ) : Integrable (iteratedDeriv n f) :=
    (hf.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure (hts n))
  have hmoment (n : ℕ) : m ^ n * ‖𝓕 f η‖ ≤ (2 * A) * (n.factorial : ℝ) ^ s := by
    have hfourier := norm_fourier_le_two_mul_of_support
      (subset_closure.trans (hts n))
      (fun _ hx ↦ norm_iteratedDeriv_le_of_gevreyNorm hR _ hfin n hx) η
    rw [Real.fourier_iteratedDeriv (N := ⊤) hf (fun n _ ↦ hint n) (by simp),
      norm_smul, norm_pow] at hfourier
    have hz : ‖(2 * (π : ℂ) * Complex.I * η)‖ = 2 * π * |η| := by
      simp [Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
    rw [hz] at hfourier
    calc
      m ^ n * ‖𝓕 f η‖ = R ^ n * ((2 * π * |η|) ^ n * ‖𝓕 f η‖) := by
        rw [show m = R * (2 * π * |η|) by dsimp [m]; ring, mul_pow, mul_assoc]
      _ ≤ R ^ n * (2 * (A * (n.factorial : ℝ) ^ s / R ^ n)) :=
        mul_le_mul_of_nonneg_left hfourier (by positivity)
      _ = (2 * A) * (n.factorial : ℝ) ^ s := by field_simp
  have hπ := Real.pi_pos
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have h := Real.le_exp_of_factorial_bounds (zero_lt_one.trans_le hs) hm
    (show 0 ≤ 2 * A by dsimp [A]; positivity) hmoment
  calc
    _ ≤ _ := h
    _ = _ := by
      dsimp [m, A]
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * π * R) (abs_nonneg η)]
      ring_nf

private theorem smooth_and_vanish_deriv_comp {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGsym : IsSymmetricTransition G) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (deriv (fun x ↦ g (G x))) ∧
      ∀ x, 1 < |x| → deriv (fun x ↦ g (G x)) x = 0 := by
  refine ⟨(contDiff_infty_iff_deriv.mp (hg.comp hG)).2, fun x hx ↦ ?_⟩
  have houtside : x < -1 ∨ 1 < x := by
    by_contra! h
    exact (not_le_of_gt hx) (abs_le.mpr h)
  rcases houtside with hx | hx
  · have heq : (fun y ↦ g (G y)) =ᶠ[𝓝 x] fun _ ↦ g 0 :=
      eventuallyEq_of_mem (Iio_mem_nhds hx) fun y hy ↦ congrArg g (hGsym.eq_zero hy.le)
    rw [heq.deriv_eq, deriv_const]
  · have heq : (fun y ↦ g (G y)) =ᶠ[𝓝 x] fun _ ↦ g 1 :=
      eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ congrArg g (hGsym.eq_one hy.le)
    rw [heq.deriv_eq, deriv_const]

private theorem smooth_and_vanish_of_mem_profiles {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGsym : IsSymmetricTransition G) {σ : ℝ} {f : ℝ → ℂ} (hf : f ∈ transitionProfiles G σ) :
    ContDiff ℝ ∞ f ∧ ∀ x, 1 < |x| → f x = 0 := by
  have hsin : ContDiff ℝ ∞ (fun y : ℝ ↦ (Real.sin (π / 2 * y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hcos : ContDiff ℝ ∞ (fun y : ℝ ↦ (Real.cos (π / 2 * y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hexp : ContDiff ℝ ∞ (fun y : ℝ ↦ Complex.exp (π * σ * y * Complex.I)) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  rcases hf with rfl | rfl | rfl | rfl
  · exact smooth_and_vanish_deriv_comp hG hGsym hsin
  · exact smooth_and_vanish_deriv_comp hG hGsym hcos
  · exact smooth_and_vanish_deriv_comp hG hGsym (hexp.mul hcos)
  · exact smooth_and_vanish_deriv_comp hG hGsym (hexp.neg.mul hsin)

/-- The Gevrey cutoff is a symmetric transition and satisfies the Gevrey Fourier
bound for some positive prefactor and decay rate. `module: gevrey-cutoff.cutoff` -/
theorem gevreyCutoff_fourierBound (s₀ : ℝ) (hs : 1 < s₀) :
    IsSymmetricTransition (gevreyCutoff s₀) ∧
      ∃ F > 0, ∃ κ > 0, GevreyFourierBound (gevreyCutoff s₀) s₀ F κ := by
  obtain ⟨hG, hsym⟩ := gevreyCutoff_isSymmetricTransition s₀ hs
  obtain ⟨R, hR, hfin⟩ := gevreyCutoff_profiles s₀ hs
  let κ := (s₀ / Real.exp 1) * (2 * π * R) ^ (1 / s₀)
  have hκ : 0 < κ := by dsimp [κ]; have := Real.pi_pos; positivity
  let profiles := ⋃ σ ∈ ({1, -1} : Set ℝ), transitionProfiles (gevreyCutoff s₀) σ
  have hprofiles : profiles.Finite :=
    (show ({1, -1} : Set ℝ).Finite by simp).biUnion fun σ _ ↦ by simp [transitionProfiles]
  let prefactor (f : ℝ → ℂ) := 2 * Real.exp s₀ * (gevreyNorm s₀ R (Icc (-1) 1) f).toReal
  obtain ⟨F, hF⟩ := (hprofiles.image prefactor).bddAbove
  refine ⟨hsym, max F 1, zero_lt_one.trans_le (le_max_right ..), κ, hκ, hG, ?_⟩
  intro σ hσ f hf η
  obtain ⟨hfs, hfsupp⟩ := smooth_and_vanish_of_mem_profiles hG hsym hf
  have hfF : prefactor f ≤ F :=
    hF ⟨f, mem_iUnion₂.mpr ⟨σ, hσ, hf⟩, rfl⟩
  refine (norm_fourier_le_of_gevreyNorm hs.le hR hfs hfsupp (hfin σ hσ f hf) η).trans ?_
  rw [show -(s₀ / Real.exp 1) * (2 * π * R) ^ (1 / s₀) = -κ by dsimp [κ]; ring]
  exact mul_le_mul_of_nonneg_right (hfF.trans (le_max_left F 1)) (Real.exp_nonneg _)

end CftAnyons
