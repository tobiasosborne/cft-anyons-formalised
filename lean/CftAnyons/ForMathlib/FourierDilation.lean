/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Fourier integral with kernel `exp (-i t w)` and dilations

For an integrable `f : ℝ → ℂ` the function `w ↦ ∫ t, f t * exp (-i t w)` is continuous, bounded by
the `L¹` norm of `f` and tends to `0` at infinity. Dilating the function dilates the transform.
A continuous function that tends to `0` at infinity depends on a nonzero dilation uniformly
continuously, uniformly in the point.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace MeasureTheory

private theorem norm_mul_exp_neg_mul_I (z : ℂ) (t w : ℝ) :
    ‖z * Complex.exp (-(t * w) * Complex.I)‖ = ‖z‖ := by
  have := Complex.norm_exp_ofReal_mul_I (-(t * w))
  push_cast at this
  rw [norm_mul, this, mul_one]

/-- The Fourier integral of an integrable function is continuous. -/
theorem Integrable.continuous_integral_mul_exp {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous fun w : ℝ ↦ ∫ t, f t * Complex.exp (-(t * w) * Complex.I) := by
  refine continuous_of_dominated (bound := fun t ↦ ‖f t‖) (fun w ↦ ?_)
    (fun w ↦ .of_forall fun t ↦ (norm_mul_exp_neg_mul_I _ t w).le) hf.norm
    (.of_forall fun t ↦ by fun_prop)
  exact hf.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable

/-- The Fourier integral is bounded by the `L¹` norm. -/
theorem norm_integral_mul_exp_le (f : ℝ → ℂ) (w : ℝ) :
    ‖∫ t, f t * Complex.exp (-(t * w) * Complex.I)‖ ≤ ∫ t, ‖f t‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul_exp_neg_mul_I]

/-- The Riemann-Lebesgue lemma for the kernel `exp (-i t w)`. -/
theorem tendsto_integral_mul_exp_cocompact (f : ℝ → ℂ) :
    Tendsto (fun w : ℝ ↦ ∫ t, f t * Complex.exp (-(t * w) * Complex.I)) (cocompact ℝ) (𝓝 0) := by
  have hdiv : Tendsto (fun w : ℝ ↦ w * (2 * Real.pi)⁻¹) (cocompact ℝ) (cocompact ℝ) :=
    tendsto_cocompact_mul_right₀ (inv_ne_zero (by positivity))
  refine ((Real.tendsto_integral_exp_smul_cocompact f).comp hdiv).congr fun w ↦ ?_
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The dilated kernel `ε⁻¹ f (t / ε)` of an integrable function is integrable. -/
theorem Integrable.inv_mul_comp_div {f : ℝ → ℂ} (hf : Integrable f) (ε : ℝ) :
    Integrable fun t : ℝ ↦ (ε : ℂ)⁻¹ * f (t / ε) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp
  · exact (hf.comp_div hε).const_mul _

/-- The substitution `s = ε u` in an integral against the norm of a dilated kernel. -/
theorem integral_norm_inv_mul_comp_div_mul (h : ℝ → ℂ) (p : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ s, ‖(ε : ℂ)⁻¹ * h (s / ε)‖ * p s = ∫ u, ‖h u‖ * p (ε * u) := by
  have hs := Measure.integral_comp_div (fun u ↦ ε⁻¹ * (‖h u‖ * p (ε * u))) ε
  rw [integral_const_mul ε⁻¹ fun u ↦ ‖h u‖ * p (ε * u), smul_eq_mul, abs_of_pos hε,
    mul_inv_cancel_left₀ hε.ne'] at hs
  rw [← hs]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε.le,
    mul_div_cancel₀ s hε.ne', mul_assoc]

/-- The dilated kernel `ε⁻¹ h (t / ε)` has the `L¹` norm of `h`. -/
theorem integral_norm_inv_mul_comp_div (h : ℝ → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ s, ‖(ε : ℂ)⁻¹ * h (s / ε)‖ = ∫ u, ‖h u‖ := by
  simpa using integral_norm_inv_mul_comp_div_mul h (fun _ ↦ 1) hε

/-- A bounded continuous function in a normed space against a dilated kernel is integrable. -/
theorem Integrable.dilation_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : ℝ → ℂ} (hg : Integrable g) (ε : ℝ) {c : ℝ → F} (hc : Continuous c) {C : ℝ}
    (hC : ∀ t, ‖c t‖ ≤ C) : Integrable fun t : ℝ ↦ ((ε : ℂ)⁻¹ * g (t / ε)) • c t :=
  (hg.inv_mul_comp_div ε).smul_bdd C hc.aestronglyMeasurable (.of_forall hC)

/-- An average with the dilated kernel is bounded by the `L¹` norm of the kernel. -/
theorem norm_integral_dilation_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : ℝ → ℂ} (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) {c : ℝ → F} {C : ℝ}
    (hC : ∀ t, ‖c t‖ ≤ C) : ‖∫ t : ℝ, ((ε : ℂ)⁻¹ * g (t / ε)) • c t‖ ≤ (∫ t, ‖g t‖) * C := by
  rw [← integral_norm_inv_mul_comp_div g hε]
  refine (norm_integral_le_of_norm_le ((hg.inv_mul_comp_div ε).norm.mul_const C)
    (.of_forall fun t ↦ ?_)).trans_eq (integral_mul_const _ _)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

/-- The Fourier integral of the dilated kernel `ε⁻¹ f (t / ε)` at `s` is that of `f` at `ε s`. -/
theorem integral_inv_mul_comp_div_mul_exp (f : ℝ → ℂ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ∫ t : ℝ, (ε : ℂ)⁻¹ * f (t / ε) * Complex.exp (-(t * s) * Complex.I) =
      ∫ u : ℝ, f u * Complex.exp (-(u * (ε * s : ℝ)) * Complex.I) := by
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have h := Measure.integral_comp_div
    (fun u : ℝ ↦ f u * Complex.exp (-(u * (ε * s : ℝ)) * Complex.I)) ε
  rw [abs_of_pos hε, Complex.real_smul] at h
  rw [← inv_mul_eq_iff_eq_mul₀ hε', ← integral_const_mul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [mul_assoc]
  congr 4
  push_cast
  field_simp

end MeasureTheory

/-- A continuous function on `ℝ` that tends to `0` at infinity changes little under a small change
of a positive dilation, uniformly on `ℝ`. -/
theorem Continuous.eventually_forall_dist_comp_mul_lt {E : Type*} [SeminormedAddCommGroup E]
    {F : ℝ → E} (hF : Continuous F) (hF0 : Tendsto F (cocompact ℝ) (𝓝 0)) {a : ℝ} (ha : 0 < a)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ ε in 𝓝 a, ∀ s, dist (F (ε * s)) (F (a * s)) < η := by
  obtain ⟨δ, hδ, hFδ⟩ := Metric.uniformContinuous_iff.mp
    (hF.uniformContinuous_of_tendsto_cocompact hF0) η hη
  have hev := Metric.tendsto_nhds.mp hF0 (η / 2) (half_pos hη)
  rw [← Metric.cobounded_eq_cocompact] at hev
  obtain ⟨R₀, -, hR₀⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  set R := max R₀ 1
  have hRpos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hR {x : ℝ} (hx : R ≤ |x|) : dist (F x) 0 < η / 2 := hR₀ ((le_max_left _ _).trans hx)
  have hnear : ∀ᶠ ε in 𝓝 a, |ε - a| < δ * a / (2 * R) :=
    Metric.ball_mem_nhds a (by positivity)
  filter_upwards [hnear, eventually_gt_nhds (half_lt_self ha)] with ε hε hε2 s
  rcases le_total (2 * R / a) |s| with hs | hs
  · have hs' : 2 * R ≤ a * |s| := by rwa [div_le_iff₀' ha] at hs
    have h1 : R ≤ |ε * s| := by
      rw [abs_mul, abs_of_pos ((half_pos ha).trans hε2)]
      nlinarith [abs_nonneg s]
    have h2 : R ≤ |a * s| := by
      rw [abs_mul, abs_of_pos ha]
      linarith
    have := dist_triangle_right (F (ε * s)) (F (a * s)) 0
    linarith [hR h1, hR h2]
  · refine hFδ ?_
    rw [Real.dist_eq, ← sub_mul, abs_mul]
    calc |ε - a| * |s| ≤ |ε - a| * (2 * R / a) := by gcongr
      _ < δ * a / (2 * R) * (2 * R / a) := by gcongr
      _ = δ := by field_simp
