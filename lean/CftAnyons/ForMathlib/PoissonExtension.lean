/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import CftAnyons.ForMathlib.CauchyDensityFourier
import CftAnyons.ForMathlib.HolomorphicPointwiseLimit

/-!
# Holomorphic extension of a contraction family by its Poisson average

Let `T` be a strongly continuous family of contractions on the real line. Its Poisson average at
`z = x + i y` is the mean of `T (x + t y)` over the Cauchy density `π⁻¹ * (1 + t ^ 2)⁻¹`. It is a
contraction, it depends strongly continuously on `z`, and it is `T x` for `y = 0`. If a family acts
on a total set of vectors by the characters `exp (i m u)` with `m ≥ 0`, then its Poisson average is
`exp (i m z)` on them, so it is holomorphic in the upper half-plane. This passes to strong limits of
such families, although the limit need not have an eigenvector.

## Main result

* `exists_contractive_extension_of_tendsto`: a strong limit of families with total nonnegative
  characters has a contractive extension to the upper half-plane.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private noncomputable def cauchyDensity (t : ℝ) : ℝ := π⁻¹ * (1 + t ^ 2)⁻¹

private theorem cauchyDensity_nonneg (t : ℝ) : 0 ≤ cauchyDensity t := by
  unfold cauchyDensity
  positivity

private theorem integrable_cauchyDensity : Integrable cauchyDensity :=
  integrable_inv_one_add_sq.const_mul _

private theorem continuous_cauchyDensity : Continuous cauchyDensity :=
  continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity)

private theorem integral_cauchyDensity : ∫ t, cauchyDensity t = 1 := by
  unfold cauchyDensity
  rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

/-- The Poisson average of an orbit. -/
private noncomputable def poissonAverage (w : ℝ → E) (z : ℂ) : E :=
  ∫ t : ℝ, cauchyDensity t • w (z.re + t * z.im)

private theorem norm_cauchyDensity_smul_le {w : ℝ → E} {C : ℝ} (hb : ∀ u, ‖w u‖ ≤ C) (u t : ℝ) :
    ‖cauchyDensity t • w u‖ ≤ cauchyDensity t * C := by
  rw [norm_smul, Real.norm_of_nonneg (cauchyDensity_nonneg t)]
  exact mul_le_mul_of_nonneg_left (hb u) (cauchyDensity_nonneg t)

private theorem continuous_integrand {w : ℝ → E} (hw : Continuous w) (z : ℂ) :
    Continuous fun t : ℝ ↦ cauchyDensity t • w (z.re + t * z.im) :=
  continuous_cauchyDensity.smul (hw.comp (by fun_prop))

private theorem integrable_integrand {w : ℝ → E} (hw : Continuous w) {C : ℝ}
    (hb : ∀ u, ‖w u‖ ≤ C) (z : ℂ) :
    Integrable fun t : ℝ ↦ cauchyDensity t • w (z.re + t * z.im) :=
  (integrable_cauchyDensity.mul_const C).mono' (continuous_integrand hw z).aestronglyMeasurable
    (.of_forall fun t ↦ norm_cauchyDensity_smul_le hb _ t)

private theorem norm_poissonAverage_le {w : ℝ → E} {C : ℝ} (hb : ∀ u, ‖w u‖ ≤ C) (z : ℂ) :
    ‖poissonAverage w z‖ ≤ C := by
  refine (norm_integral_le_of_norm_le (integrable_cauchyDensity.mul_const C)
    (.of_forall fun t ↦ norm_cauchyDensity_smul_le hb _ t)).trans_eq ?_
  rw [integral_mul_const, integral_cauchyDensity, one_mul]

private theorem continuous_poissonAverage {w : ℝ → E} (hw : Continuous w) {C : ℝ}
    (hb : ∀ u, ‖w u‖ ≤ C) : Continuous (poissonAverage w) :=
  continuous_of_dominated (fun z ↦ (continuous_integrand hw z).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun t ↦ norm_cauchyDensity_smul_le hb _ t)
    (integrable_cauchyDensity.mul_const C)
    (.of_forall fun _ ↦ (hw.comp (by fun_prop)).const_smul _)

private theorem tendsto_poissonAverage {w : ℕ → ℝ → E} {v : ℝ → E} (hw : ∀ n, Continuous (w n))
    {C : ℝ} (hb : ∀ n u, ‖w n u‖ ≤ C) (h : ∀ u, Tendsto (fun n ↦ w n u) atTop (𝓝 (v u))) (z : ℂ) :
    Tendsto (fun n ↦ poissonAverage (w n) z) atTop (𝓝 (poissonAverage v z)) :=
  tendsto_integral_of_dominated_convergence (fun t ↦ cauchyDensity t * C)
    (fun n ↦ (continuous_integrand (hw n) z).aestronglyMeasurable)
    (integrable_cauchyDensity.mul_const C)
    (fun n ↦ .of_forall fun t ↦ norm_cauchyDensity_smul_le (hb n) _ t)
    (.of_forall fun _ ↦ (h _).const_smul _)

/-- The Poisson average of a strongly continuous family of contractions is a family of
contractions. -/
private theorem exists_poissonAverage_clm {T : ℝ → E →L[ℂ] E}
    (hT : ∀ ξ, Continuous fun a ↦ T a ξ) (hb : ∀ a, ‖T a‖ ≤ 1) :
    ∃ S : ℂ → E →L[ℂ] E, (∀ z, ‖S z‖ ≤ 1) ∧
      ∀ z ξ, S z ξ = poissonAverage (fun a ↦ T a ξ) z := by
  have hb' (ξ : E) (a : ℝ) : ‖T a ξ‖ ≤ ‖ξ‖ := by
    simpa using (T a).le_of_opNorm_le (hb a) ξ
  let L (z : ℂ) : E →ₗ[ℂ] E :=
    { toFun ξ := poissonAverage (fun a ↦ T a ξ) z
      map_add' ξ η := by
        simp only [poissonAverage, map_add, smul_add]
        exact integral_add (integrable_integrand (hT ξ) (hb' ξ) z)
          (integrable_integrand (hT η) (hb' η) z)
      map_smul' c ξ := by
        simp only [poissonAverage, map_smul, RingHom.id_apply, smul_comm _ c]
        exact integral_smul c _ }
  have hL (z : ℂ) (ξ : E) : ‖L z ξ‖ ≤ 1 * ‖ξ‖ := by
    rw [one_mul]
    exact norm_poissonAverage_le (hb' ξ) z
  exact ⟨fun z ↦ (L z).mkContinuous 1 (hL z),
    fun z ↦ (L z).mkContinuous_norm_le zero_le_one (hL z), fun _ _ ↦ rfl⟩

variable [CompleteSpace E]

private theorem poissonAverage_ofReal (w : ℝ → E) (a : ℝ) : poissonAverage w a = w a := by
  simp [poissonAverage, integral_smul_const, integral_cauchyDensity]

/-- The Poisson average of the character of `m ≥ 0`. -/
private theorem poissonAverage_character {m : ℝ} (hm : 0 ≤ m) (ξ : E) {z : ℂ} (hz : 0 ≤ z.im) :
    poissonAverage (fun u ↦ Complex.exp (m * u * Complex.I) • ξ) z =
      Complex.exp (m * z * Complex.I) • ξ := by
  have hs (t : ℝ) : cauchyDensity t • Complex.exp (m * (z.re + t * z.im : ℝ) * Complex.I) • ξ =
      ((π : ℂ)⁻¹ * Complex.exp (m * z.re * Complex.I) * (((1 + t ^ 2)⁻¹ : ℝ) *
        Complex.exp ((m * z.im : ℝ) * t * Complex.I))) • ξ := by
    have he : Complex.exp (m * (z.re + t * z.im : ℝ) * Complex.I) =
        Complex.exp (m * z.re * Complex.I) *
          Complex.exp ((m * z.im : ℝ) * t * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he, ← Complex.coe_smul, smul_smul]
    congr 1
    simp only [cauchyDensity]
    push_cast
    ring
  simp_rw [poissonAverage, hs]
  rw [integral_smul_const, integral_const_mul, integral_inv_one_add_sq_mul_cexp,
    abs_of_nonneg (mul_nonneg hm hz)]
  congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_right_comm, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul, Complex.ofReal_exp, mul_comm,
    ← Complex.exp_add]
  congr 1
  conv_rhs => rw [← Complex.re_add_im z]
  push_cast
  linear_combination (-(m * z.im : ℂ)) * Complex.I_sq

/-- If the vectors on which `W` acts by a character `exp (i m u)` with `m ≥ 0` are total, then the
Poisson averages of all orbits are holomorphic in the upper half-plane. -/
private theorem differentiableOn_poissonAverage {W : ℝ → E →L[ℂ] E}
    (hW : ∀ ξ, Continuous fun a ↦ W a ξ) (hb : ∀ a, ‖W a‖ ≤ 1)
    (hd : Dense (Submodule.span ℂ {ξ : E | ∃ m : ℝ, 0 ≤ m ∧
      ∀ u : ℝ, W u ξ = Complex.exp (m * u * Complex.I) • ξ} : Set E)) (ξ : E) :
    DifferentiableOn ℂ (poissonAverage fun a ↦ W a ξ) {z | 0 < z.im} := by
  obtain ⟨S, hS, hSW⟩ := exists_poissonAverage_clm hW hb
  simp_rw [← funext fun z ↦ hSW z ξ]
  have hspan {η : E} (hη : η ∈ Submodule.span ℂ {ξ : E | ∃ m : ℝ, 0 ≤ m ∧
      ∀ u : ℝ, W u ξ = Complex.exp (m * u * Complex.I) • ξ}) :
      DifferentiableOn ℂ (fun z ↦ S z η) {z | 0 < z.im} := by
    induction hη using Submodule.span_induction with
    | mem η hη =>
      obtain ⟨m, hm, hη⟩ := hη
      refine DifferentiableOn.congr (f := fun z ↦ Complex.exp (m * z * Complex.I) • η)
        (by fun_prop) fun z hz ↦ ?_
      rw [hSW, funext hη, poissonAverage_character hm η (le_of_lt hz)]
    | zero => simp
    | add η ζ _ _ h1 h2 => simpa only [map_add] using h1.fun_add h2
    | smul c η _ h => simpa only [map_smul] using h.fun_const_smul c
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp (hd ξ)
  obtain ⟨C, hC⟩ := hlim.norm.bddAbove_range
  exact differentiableOn_of_tendsto_of_norm_le (isOpen_lt continuous_const Complex.continuous_im)
    (fun n ↦ hspan (hx n))
    (fun n z _ ↦ ((S z).le_of_opNorm_le (hS z) (x n)).trans <| by
      simpa using hC (mem_range_self n))
    fun z _ ↦ ((S z).continuous.tendsto ξ).comp hlim

/-- Let the contractions `T a` be the strong limit of strongly continuous families `W n` of
contractions. Suppose that for every `n` the vectors on which `W n` acts by a character
`exp (i m u)` with `m ≥ 0` are total. Then `T` extends to a strongly continuous family of
contractions that is holomorphic in the upper half-plane. -/
theorem exists_contractive_extension_of_tendsto {T : ℝ → E →L[ℂ] E}
    (hT : ∀ ξ, Continuous fun a ↦ T a ξ) (hb : ∀ a, ‖T a‖ ≤ 1) {W : ℕ → ℝ → E →L[ℂ] E}
    (hW : ∀ n ξ, Continuous fun a ↦ W n a ξ) (hWb : ∀ n a, ‖W n a‖ ≤ 1)
    (hd : ∀ n, Dense (Submodule.span ℂ {ξ : E | ∃ m : ℝ, 0 ≤ m ∧
      ∀ u : ℝ, W n u ξ = Complex.exp (m * u * Complex.I) • ξ} : Set E))
    (h : ∀ a ξ, Tendsto (fun n ↦ W n a ξ) atTop (𝓝 (T a ξ))) :
    ∃ S : ℂ → E →L[ℂ] E, (∀ a : ℝ, S a = T a) ∧ (∀ z, ‖S z‖ ≤ 1) ∧
      (∀ ξ, Continuous fun z ↦ S z ξ) ∧
      ∀ ξ, DifferentiableOn ℂ (fun z ↦ S z ξ) {z | 0 < z.im} := by
  have hb' {A : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (ξ : E) : ‖A ξ‖ ≤ ‖ξ‖ := by
    simpa using A.le_of_opNorm_le hA ξ
  obtain ⟨S, hS, hST⟩ := exists_poissonAverage_clm hT hb
  refine ⟨S, fun a ↦ ContinuousLinearMap.ext fun ξ ↦ ?_, hS, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [hST, poissonAverage_ofReal]
  · simp_rw [hST]
    exact continuous_poissonAverage (hT ξ) fun a ↦ hb' (hb a) ξ
  · simp_rw [hST]
    exact differentiableOn_of_tendsto_of_norm_le
      (isOpen_lt continuous_const Complex.continuous_im)
      (fun n ↦ differentiableOn_poissonAverage (hW n) (hWb n) (hd n) ξ)
      (fun n z _ ↦ norm_poissonAverage_le (fun a ↦ hb' (hWb n a) ξ) z)
      fun z _ ↦ tendsto_poissonAverage (fun n ↦ hW n ξ) (fun n a ↦ hb' (hWb n a) ξ) (h · ξ) z
