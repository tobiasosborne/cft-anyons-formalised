/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.GevreyCutoff
public import CftAnyons.Defs.SymmetricTransition
public import CftAnyons.Defs.TransitionProfiles
public import CftAnyons.ForMathlib.IteratedDeriv
public import CftAnyons.Results.Modes.GevreyBumpBound
public import CftAnyons.Results.Modes.GevreyNormRules
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The Gevrey cutoff and the Gevrey norms of its profiles -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Real

namespace CftAnyons

private noncomputable abbrev density (s : ℝ) (x : ℝ) : ℝ :=
  gevreyBump s (1 + x) * gevreyBump s (1 - x)

private noncomputable abbrev mass (s : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, density s t

private theorem contDiff_density {s : ℝ} (hs : 1 < s) : ContDiff ℝ ∞ (density s) := by
  have hb := contDiff_gevreyBump s hs
  exact (hb.comp (contDiff_const.add contDiff_id)).mul
    (hb.comp (contDiff_const.sub contDiff_id))

private theorem mass_pos {s : ℝ} (hs : 1 < s) : 0 < mass s := by
  refine intervalIntegral.integral_pos (by norm_num) (contDiff_density hs).continuous.continuousOn
    (fun x _ ↦ mul_nonneg (gevreyBump_nonneg ..) (gevreyBump_nonneg ..)) ⟨0, by norm_num, ?_⟩
  have h : 0 < gevreyBump s 1 := by rw [gevreyBump_of_pos zero_lt_one]; positivity
  simpa only [density, add_zero, sub_zero] using mul_pos h h

private theorem hasDerivAt_cutoff {s : ℝ} (hs : 1 < s) (x : ℝ) :
    HasDerivAt (gevreyCutoff s) (density s x / mass s) x := by
  have hc := (contDiff_density hs).continuous
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ := volume) (-1) x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [show gevreyCutoff s = _ from funext (gevreyCutoff_of_one_lt hs)]
  exact hd.div_const (mass s)

private theorem integral_density_of_le {s a b : ℝ} (ha : a ≤ -1) (hb : b ≤ -1) :
    (∫ t in a..b, density s t) = 0 := by
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro t ht
  have h : t ≤ -1 := ht.2.trans (max_le ha hb)
  simp [density, gevreyBump_of_nonpos (show 1 + t ≤ 0 by linarith)]

private theorem integral_density_of_ge {s a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∫ t in a..b, density s t) = 0 := by
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro t ht
  have h : 1 ≤ t := (le_min ha hb).trans ht.1
  simp [density, gevreyBump_of_nonpos (sub_nonpos.mpr h)]

/-- The Gevrey cutoff is smooth and is a symmetric transition.
`module: gevrey-profiles.transition` -/
theorem gevreyCutoff_isSymmetricTransition (s₀ : ℝ) (hs : 1 < s₀) :
    ContDiff ℝ ∞ (gevreyCutoff s₀) ∧ IsSymmetricTransition (gevreyCutoff s₀) := by
  have hc := (contDiff_density hs).continuous
  have hB := (mass_pos hs).ne'
  have hderiv : deriv (gevreyCutoff s₀) = fun x ↦ density s₀ x / mass s₀ :=
    funext fun x ↦ (hasDerivAt_cutoff hs x).deriv
  refine ⟨contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_cutoff hs x).differentiableAt, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hderiv]
    exact (contDiff_density hs).div_const _
  · intro x hx
    rw [gevreyCutoff_of_one_lt hs, integral_density_of_le le_rfl hx, zero_div]
  · intro x hx
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-1) 1) (hc.intervalIntegrable 1 x)
    rw [integral_density_of_ge le_rfl hx, add_zero] at hadd
    rw [gevreyCutoff_of_one_lt hs, ← hadd]
    exact div_self hB
  · intro x
    have hneg : (∫ t in (-1 : ℝ).. -x, density s₀ t) = ∫ t in x..1, density s₀ t := by
      calc
        _ = ∫ t in (-1 : ℝ).. -x, density s₀ (-t) := by
          apply intervalIntegral.integral_congr
          intro t _
          simp [density, sub_eq_add_neg, mul_comm]
        _ = _ := by rw [intervalIntegral.integral_comp_neg, neg_neg, neg_neg]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-1) x) (hc.intervalIntegrable x 1)
    rw [gevreyCutoff_of_one_lt hs (-x), gevreyCutoff_of_one_lt hs x, hneg]
    change (∫ t in x..1, density s₀ t) / mass s₀ = 1 - (∫ t in (-1 : ℝ)..x, density s₀ t) / mass s₀
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, hadd]
    exact div_self hB

private theorem gevreyNorm_ne_top_of_iteratedDeriv_bound {s R C : ℝ} (hR : 0 < R)
    (hC : 0 < C) (hRC : R * C < 1) (J : Set ℝ) {f : ℝ → ℂ}
    (hf : ∀ (n : ℕ) (x : ℝ), ‖iteratedDeriv n f x‖ ≤ C ^ n * (n.factorial : ℝ) ^ s) :
    gevreyNorm s R J f ≠ ⊤ := by
  have hRC₀ := mul_nonneg hR.le hC.le
  have hgeom : Summable (fun n : ℕ ↦ (R * C) ^ n) :=
    summable_geometric_of_lt_one hRC₀ hRC
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' n : ℕ, (R * C) ^ n)) ENNReal.ofReal_ne_top
  unfold gevreyNorm
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hRC₀ _) hgeom]
  refine tsum_le_tsum fun n ↦ ?_
  have hfac : 0 < (n.factorial : ℝ) ^ s := by positivity
  calc
    _ ≤ ENNReal.ofReal (R ^ n / (n.factorial : ℝ) ^ s) *
        ENNReal.ofReal (C ^ n * (n.factorial : ℝ) ^ s) :=
      mul_le_mul_right (iSup₂_le fun x _ ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hf n x)) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow]
      field_simp

private theorem gevreyNorm_mul_ne_top {s R : ℝ} (hs : 1 ≤ s) (hR : 0 < R)
    {J : Set ℝ} {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfn : gevreyNorm s R J f ≠ ⊤) (hgn : gevreyNorm s R J g ≠ ⊤) :
    gevreyNorm s R J (f * g) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hfn hgn) (gevreyNorm_mul_le hs hR J hf hg)

private theorem gevreyNorm_const_mul_ne_top {s R : ℝ} {J : Set ℝ} (c : ℂ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfin : gevreyNorm s R J f ≠ ⊤) :
    gevreyNorm s R J (fun x ↦ c * f x) ≠ ⊤ := by
  rw [gevreyNorm_const_mul s R J c hf]
  exact ENNReal.mul_ne_top (by simp) hfin

private theorem gevreyNorm_cutoff_deriv_ne_top {s C R : ℝ} (hs : 1 < s) (hR : 0 < R)
    (hC : 0 < C) (hRC : R * C < 1) (J : Set ℝ)
    (hb : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n (gevreyBump s) x| ≤
      C ^ n * (n.factorial : ℝ) ^ s) :
    gevreyNorm s R J (deriv (fun x ↦ (gevreyCutoff s x : ℂ))) ≠ ⊤ := by
  let ρ : ℝ → ℂ := fun t ↦ gevreyBump s t
  have hρ : ContDiff ℝ ∞ ρ := Complex.ofRealCLM.contDiff.comp (contDiff_gevreyBump s hs)
  have hbound (n : ℕ) (x : ℝ) : ‖iteratedDeriv n ρ x‖ ≤ C ^ n * (n.factorial : ℝ) ^ s := by
    change ‖iteratedDeriv n (Complex.ofRealCLM ∘ gevreyBump s) x‖ ≤ _
    rw [Complex.ofRealCLM.comp_iteratedDeriv n ((contDiff_gevreyBump s hs).of_le (by simp))]
    change ‖((iteratedDeriv n (gevreyBump s) x : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hb n x
  have h₁ : gevreyNorm s R J (fun x ↦ ρ (1 + x)) ≠ ⊤ := by
    refine gevreyNorm_ne_top_of_iteratedDeriv_bound hR hC hRC J fun n x ↦ ?_
    rw [iteratedDeriv_comp_const_add]
    exact hbound n _
  have h₂ : gevreyNorm s R J (fun x ↦ ρ (1 - x)) ≠ ⊤ := by
    refine gevreyNorm_ne_top_of_iteratedDeriv_bound hR hC hRC J fun n x ↦ ?_
    rw [iteratedDeriv_comp_const_sub]
    simpa using hbound n (1 - x)
  have hρ₁ : ContDiff ℝ ∞ (fun x ↦ ρ (1 + x)) := hρ.comp (contDiff_const.add contDiff_id)
  have hρ₂ : ContDiff ℝ ∞ (fun x ↦ ρ (1 - x)) := hρ.comp (contDiff_const.sub contDiff_id)
  have hd : deriv (fun x ↦ (gevreyCutoff s x : ℂ)) =
      fun x ↦ (mass s : ℂ)⁻¹ * (ρ (1 + x) * ρ (1 - x)) := by
    funext x
    rw [(hasDerivAt_cutoff hs x).ofReal_comp.deriv]
    simp [ρ, density, div_eq_inv_mul]
  rw [hd]
  exact gevreyNorm_const_mul_ne_top _ (hρ₁.mul hρ₂)
    (gevreyNorm_mul_ne_top hs.le hR hρ₁ hρ₂ h₁ h₂)

private theorem gevreyNorm_deriv_exp_sum_ne_top {s R : ℝ} (hs : 1 ≤ s) (hR : 0 < R)
    {J : Set ℝ} {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (hGn : gevreyNorm s R J G ≠ ⊤)
    (hG'n : gevreyNorm s R J (deriv G) ≠ ⊤) (a b c d : ℂ) :
    gevreyNorm s R J
      (deriv (fun x ↦ a * Complex.exp (c * G x) + b * Complex.exp (d * G x))) ≠ ⊤ := by
  have hG' := (contDiff_infty_iff_deriv.mp hG).2
  have hexp (c : ℂ) : ContDiff ℝ ∞ (fun x ↦ Complex.exp (c * G x)) :=
    (contDiff_const.mul hG).cexp
  have hprod (c : ℂ) : gevreyNorm s R J ((fun x ↦ Complex.exp (c * G x)) * deriv G) ≠ ⊤ :=
    gevreyNorm_mul_ne_top hs hR (hexp c) hG' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (gevreyNorm_cexp_le hs hR J (contDiff_const.mul hG)
        (gevreyNorm_const_mul_ne_top c hG hGn))) hG'n
  have hderiv (a c : ℂ) (x : ℝ) :
      HasDerivAt (fun x ↦ a * Complex.exp (c * G x))
        ((a * c) * (Complex.exp (c * G x) * deriv G x)) x := by
    have h := ((((hG.differentiable (by simp) x).hasDerivAt.const_mul c).cexp).const_mul a)
    convert h using 1
    ring
  have heq : deriv (fun x ↦ a * Complex.exp (c * G x) + b * Complex.exp (d * G x)) =
      (fun x ↦ (a * c) * (Complex.exp (c * G x) * deriv G x)) +
        (fun x ↦ (b * d) * (Complex.exp (d * G x) * deriv G x)) :=
    funext fun x ↦ ((hderiv a c x).add (hderiv b d x)).deriv
  rw [heq]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨gevreyNorm_const_mul_ne_top _ ((hexp c).mul hG') (hprod c),
       gevreyNorm_const_mul_ne_top _ ((hexp d).mul hG') (hprod d)⟩)
    (gevreyNorm_add_le s R J (contDiff_const.mul ((hexp c).mul hG'))
      (contDiff_const.mul ((hexp d).mul hG')))

/-- The four profile derivatives at each sign have finite Gevrey norm at a common
positive radius. `module: gevrey-profiles.profiles` -/
theorem gevreyCutoff_profiles (s₀ : ℝ) (hs : 1 < s₀) :
    ∃ R > 0, ∀ σ ∈ ({1, -1} : Set ℝ), ∀ f ∈ transitionProfiles (gevreyCutoff s₀) σ,
      gevreyNorm s₀ R (Set.Icc (-1) 1) f ≠ ⊤ := by
  obtain ⟨C, hC, hb⟩ := norm_iteratedDeriv_gevreyBump_le s₀ hs
  let R : ℝ := 1 / (4 * C)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRC : R * C < 1 := by
    dsimp [R]
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (show 0 < 4 * C by positivity)]
    nlinarith
  let J := Icc (-1 : ℝ) 1
  let G : ℝ → ℂ := fun x ↦ gevreyCutoff s₀ x
  have hG : ContDiff ℝ ∞ G :=
    Complex.ofRealCLM.contDiff.comp (gevreyCutoff_isSymmetricTransition s₀ hs).1
  have hG'n : gevreyNorm s₀ R J (deriv G) ≠ ⊤ :=
    gevreyNorm_cutoff_deriv_ne_top hs hR hC hRC J hb
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (f := fun x ↦ ‖G x‖)
    hG.continuous.norm.continuousOn
  have hsup : (⨆ x ∈ J, ‖G x‖ₑ) ≤ ENNReal.ofReal K := by
    refine iSup₂_le fun x hx ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hK ⟨x, hx, rfl⟩)
  have hGn : gevreyNorm s₀ R J G ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG'n⟩)
      (gevreyNorm_le_of_deriv hs.le hR J hG)
  -- Each of the four primitives is a sum of two exponentials of scalar multiples of G.
  let c : ℂ := (π / 2 : ℝ) * Complex.I
  have hfin := gevreyNorm_deriv_exp_sum_ne_top hs.le hR hG hGn hG'n
  refine ⟨R, hR, fun σ _ f hf ↦ ?_⟩
  let d : ℂ := (π * σ : ℝ) * Complex.I
  have harg (x : ℝ) : (↑(π / 2 * gevreyCutoff s₀ x) : ℂ) * Complex.I = c * G x := by
    simp only [c, G, Complex.ofReal_mul]
    ring
  have hsin (x : ℝ) : (Real.sin (π / 2 * gevreyCutoff s₀ x) : ℂ) =
      -(Complex.I / 2) * Complex.exp (c * G x) +
        (Complex.I / 2) * Complex.exp (-c * G x) := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul, harg]
    simp only [neg_mul]
    ring
  have hcos (x : ℝ) : (Real.cos (π / 2 * gevreyCutoff s₀ x) : ℂ) =
      (2 : ℂ)⁻¹ * Complex.exp (c * G x) + (2 : ℂ)⁻¹ * Complex.exp (-c * G x) := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul, harg, neg_mul]
    ring
  have hexp (x : ℝ) : Complex.exp (π * σ * gevreyCutoff s₀ x * Complex.I) =
      Complex.exp (d * G x) := by
    congr 1
    simp only [d, G, Complex.ofReal_mul]
    ring
  have hsum (a b : ℂ) (x : ℝ) :
      Complex.exp (d * G x) * (a * Complex.exp (c * G x) + b * Complex.exp (-c * G x)) =
        a * Complex.exp ((d + c) * G x) + b * Complex.exp ((d + -c) * G x) := by
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
    ring
  simp only [transitionProfiles, mem_insert_iff, mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · rw [funext hsin]
    exact hfin _ _ _ _
  · rw [funext hcos]
    exact hfin _ _ _ _
  · have h (x : ℝ) := hsum (2 : ℂ)⁻¹ (2 : ℂ)⁻¹ x
    simp_rw [← hcos, ← hexp] at h
    rw [funext h]
    exact hfin _ _ _ _
  · have h (x : ℝ) : -Complex.exp (π * σ * gevreyCutoff s₀ x * Complex.I) *
        ↑(Real.sin (π / 2 * gevreyCutoff s₀ x)) =
        (Complex.I / 2) * Complex.exp ((d + c) * G x) +
          -(Complex.I / 2) * Complex.exp ((d + -c) * G x) := by
      rw [hexp, hsin, ← hsum]
      ring
    rw [funext h]
    exact hfin _ _ _ _

end CftAnyons
