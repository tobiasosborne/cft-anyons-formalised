/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HasWeakLimit
public import CftAnyons.Defs.ThermallyContinuous
public import CftAnyons.ForMathlib.CfcFiniteSpectrum
public import CftAnyons.Results.Limits.ExtendedTraceNorm
public import CftAnyons.Results.Limits.ThermalEscapeTest
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! # A probe whose distributional limit misses its equal-time value

On `ℂ²` let the heats be `diag(1, e^{-k})` and let the probe exchange the two basis vectors. The
heats converge to the projection onto the first vector, and the probe has weak limit `0`. Its vacuum
two-point function is `e^{ik(s - t)}`. It is `1` at equal times, although it tends to `0` as a
distribution in the two times. The thermal defect of the probe tends to `2` at every time scale, so
the short-time thermal test rejects the probe.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

local notation "E" => EuclideanSpace ℂ (Fin 2)
local notation "e₀" => (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))
local notation "e₁" => (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2))

private theorem eq_smul_add_smul (v : E) : v = v 0 • e₀ + v 1 • e₁ := by
  ext i
  fin_cases i <;> simp

open scoped ComplexOrder in
private theorem diagonal_nonneg (d : Fin 2 → ℝ) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal (fun i ↦ (d i : ℂ))) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ← ContinuousLinearMap.isPositive_toLinearMap_iff,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isPositive_toEuclideanLin_iff,
    Matrix.posSemidef_diagonal_iff]
  exact fun i ↦ RCLike.ofReal_nonneg.mpr (hd i)

/-- Step <1>1: the diagonal operators with eigenvalues `1` and `c`. -/
private theorem exists_heat {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ X : E →L[ℂ] E, (X e₀ = e₀ ∧ X e₁ = (c : ℂ) • e₁) ∧ 0 ≤ X ∧ X ≤ 1 ∧
      Function.Injective X := by
  let D (d : Fin 2 → ℝ) : E →L[ℂ] E :=
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal (fun i ↦ (d i : ℂ)))
  have hD (d : Fin 2 → ℝ) (v : E) (i : Fin 2) : D d v i = (d i : ℂ) * v i := by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  refine ⟨D ![1, c], ⟨?_, ?_⟩, diagonal_nonneg _ ?_, ?_, ?_⟩
  · ext i
    rw [hD]
    fin_cases i <;> simp
  · ext i
    rw [hD]
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp [hc.le]
  · rw [← sub_nonneg]
    convert diagonal_nonneg ![0, 1 - c] (by intro i; fin_cases i <;> simp [hc1]) using 1
    ext v i
    change v i - D ![1, c] v i = D ![0, 1 - c] v i
    rw [hD, hD]
    fin_cases i <;> simp [sub_mul]
  · intro v w h
    ext i
    have hi := congr($h i)
    rw [hD, hD] at hi
    refine mul_left_cancel₀ ?_ hi
    fin_cases i <;> simp [hc.ne']

/-- Step <1>6: the swap of the two basis vectors. -/
private theorem exists_swap :
    ∃ B : E →L[ℂ] E, B e₀ = e₁ ∧ B e₁ = e₀ ∧ ContinuousLinearMap.adjoint B = B := by
  refine ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![0, 1; 1, 0], ?_, ?_, ?_⟩
  · ext i
    rw [Matrix.ofLp_toEuclideanCLM]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · ext i
    rw [Matrix.ofLp_toEuclideanCLM]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

/-- Step <1>3: the embedding of `ℂ` along the first basis vector. -/
private theorem exists_limitEmb : ∃ J : ℂ →ₗᵢ[ℂ] E, (∀ z, J z = z • e₀) ∧
    ∀ v, ContinuousLinearMap.adjoint J.toContinuousLinearMap v = v 0 := by
  let J : ℂ →ₗᵢ[ℂ] E := ⟨LinearMap.toSpanSingleton ℂ E e₀, fun z ↦ by simp [norm_smul]⟩
  have hJ (z : ℂ) : J z = z • e₀ := rfl
  refine ⟨J, hJ, fun v ↦ ext_inner_left ℂ fun z ↦ ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪J z, v⟫_ℂ = _
  rw [hJ, inner_smul_left, EuclideanSpace.inner_single_left]
  simp [mul_comm]

/-- Step <1>4: the trace norm of an operator that sees only the second coordinate. -/
private theorem extendedTraceNorm_le_of_apply {T : E →L[ℂ] E} {c : ℝ} (hc : 0 ≤ c)
    (hT : ∀ v, T v = ((c : ℂ) * v 1) • e₁) : extendedTraceNorm T ≤ ENNReal.ofReal c := by
  have hr : Module.finrank ℂ (LinearMap.range T.toLinearMap) ≤ 1 := by
    have hle : LinearMap.range T.toLinearMap ≤ Submodule.span ℂ {e₁} := by
      rintro _ ⟨v, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨_, (hT v).symm⟩
    refine (Submodule.finrank_mono hle).trans ?_
    simpa using finrank_span_le_card (R := ℂ) ({e₁} : Set E)
  have hn : ‖T‖ ≤ c := by
    refine T.opNorm_le_bound hc fun v ↦ ?_
    rw [hT, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    simpa using mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v 1) hc
  calc extendedTraceNorm T ≤ _ := extendedTraceNorm_le_finrank_mul T
    _ ≤ 1 * ENNReal.ofReal c := by
      gcongr
      · exact_mod_cast hr
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hn
    _ = _ := one_mul _

private theorem tendsto_exp_neg_natCast :
    Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- Steps <1>2 to <1>5: the heat limit. -/
private theorem exists_heatLimit {X : ℕ → E →L[ℂ] E}
    (hX : ∀ k : ℕ, X k e₀ = e₀ ∧ X k e₁ = (Real.exp (-(k : ℝ)) : ℂ) • e₁)
    (h0 : ∀ k, 0 ≤ X k) (h1 : ∀ k, X k ≤ 1) (hi : ∀ k, Function.Injective (X k)) :
    ∃ P : HeatLimit (atTop : Filter ℕ) (fun _ : ℕ ↦ E) E ℂ,
      (∀ k, P.heat k = X k) ∧ P.limitHeat = 1 ∧ (∀ k, P.emb k = LinearIsometry.id) ∧
      (∀ z : ℂ, P.limitEmb z = z • e₀) := by
  obtain ⟨J, hJ, hJa⟩ := exists_limitEmb
  refine ⟨⟨X, h0, h1, hi, 1, zero_le_one, le_rfl, Function.injective_id,
    fun _ ↦ LinearIsometry.id, J, ?_, ?_⟩, fun _ ↦ rfl, rfl, fun _ ↦ rfl, hJ⟩
  · refine ne_top_of_le_ne_top ?_ (extendedTraceNorm_le_finrank_mul (1 : ℂ →L[ℂ] ℂ))
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) eNorm_ne_top
  · have hlim := ENNReal.tendsto_ofReal tendsto_exp_neg_natCast
    rw [ENNReal.ofReal_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun k ↦ extendedTraceNorm_le_of_apply (Real.exp_pos _).le fun v ↦ ?_
    rw [LinearIsometry.id_toContinuousLinearMap, ContinuousLinearMap.adjoint_id]
    change X k v - J (ContinuousLinearMap.adjoint J.toContinuousLinearMap v) = _
    rw [hJa, hJ]
    conv_lhs => rw [eq_smul_add_smul v]
    rw [map_add, map_smul, map_smul, (hX k).1, (hX k).2, smul_smul, mul_comm]
    simp

/-- Step <1>7: the weak limit. -/
private theorem hasWeakLimit_swap {B : E →L[ℂ] E} (hB : B e₀ = e₁)
    (P : HeatLimit (atTop : Filter ℕ) (fun _ : ℕ ↦ E) E ℂ)
    (hj : ∀ k, P.emb k = LinearIsometry.id) (hJ : ∀ z : ℂ, P.limitEmb z = z • e₀) :
    P.HasWeakLimit (fun _ ↦ B) 0 := by
  intro ξ η
  refine tendsto_const_nhds.congr fun k ↦ ?_
  rw [hj, LinearIsometry.id_toContinuousLinearMap, ContinuousLinearMap.adjoint_id]
  change _ = ⟪P.limitEmb η, B (P.limitEmb ξ)⟫_ℂ
  rw [hJ, hJ, map_smul, hB, inner_smul_left, inner_smul_right]
  simp [EuclideanSpace.inner_single_left]

/-- Step <1>9 for one eigenvector. -/
private theorem stripUnitary_apply {X : E →L[ℂ] E} (h0 : 0 ≤ X) {x : ℝ} (hx : 0 < x) {v : E}
    (hv : X v = (x : ℂ) • v) (t : ℝ) :
    stripUnitary X t v = Complex.exp (-(t * Real.log x) * Complex.I) • v := by
  have h := congr($(stripUnitary_comp X t (exists_stripUnitary X t)) v)
  rw [ContinuousLinearMap.comp_apply, hv, map_smul,
    ContinuousLinearMap.cfc_apply_of_apply_eq_smul _ X hv h0.isSelfAdjoint.isStarNormal,
    Complex.norm_real, Real.norm_of_nonneg hx.le, mul_smul] at h
  exact smul_right_injective E (Complex.ofReal_ne_zero.2 hx.ne') h

/-- Steps <1>9 to <1>11: the matrix element. -/
private theorem inner_timeTranslate_swap {X B : E →L[ℂ] E} {k : ℕ} (h0 : 0 ≤ X)
    (hX : X e₀ = e₀ ∧ X e₁ = (Real.exp (-(k : ℝ)) : ℂ) • e₁) (hB0 : B e₀ = e₁) (hB1 : B e₁ = e₀)
    (s t : ℝ) : ⟪e₀, (timeTranslate X t B ∘L timeTranslate X s B) e₀⟫_ℂ =
      Complex.exp (Complex.I * k * (s - t)) := by
  have hU0 (r : ℝ) : stripUnitary X r e₀ = e₀ := by
    simpa using stripUnitary_apply h0 one_pos (by simpa using hX.1) r
  have hU1 (r : ℝ) : stripUnitary X r e₁ = Complex.exp (Complex.I * k * r) • e₁ := by
    rw [stripUnitary_apply h0 (Real.exp_pos _) hX.2, Real.log_exp]
    congr 2
    push_cast
    ring
  simp only [timeTranslate, ContinuousLinearMap.comp_apply, hU0, hU1, hB0, hB1, map_smul,
    inner_smul_right]
  rw [EuclideanSpace.inner_single_left, ← mul_assoc, ← Complex.exp_add]
  simp only [PiLp.single_apply, ite_true, map_one, mul_one]
  congr 1
  push_cast
  ring

/-- Steps <1>12 and <1>13: the Riemann–Lebesgue lemma along the functionals `k (t - s) / 2π`. -/
private theorem tendsto_integral_exp_gap (g : ℝ × ℝ → ℂ) : Tendsto (fun k : ℕ ↦
    ∫ p : ℝ × ℝ, g p * Complex.exp (Complex.I * k * (p.2 - p.1))) atTop (𝓝 0) := by
  let w (k : ℕ) : StrongDual ℝ (ℝ × ℝ) :=
    ((k : ℝ) / (2 * Real.pi)) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hw (k : ℕ) (p : ℝ × ℝ) : w k p = (k : ℝ) / (2 * Real.pi) * (p.1 - p.2) := rfl
  have hn (k : ℕ) : (k : ℝ) / (2 * Real.pi) ≤ ‖w k‖ := by
    have h := (w k).unit_le_opNorm (1, 0) (by simp [Prod.norm_def])
    rw [hw] at h
    refine le_trans ?_ h
    simp
  have ht : Tendsto w atTop (cocompact (StrongDual ℝ (ℝ × ℝ))) := by
    refine Tendsto.mono_right ?_ Metric.cobounded_le_cocompact
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono hn
      (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine ((tendsto_integral_exp_smul_cocompact g volume).comp ht).congr fun k ↦ ?_
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  change Real.fourierChar (-w k p) • g p = _
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm, hw]
  congr 2
  push_cast
  field_simp
  ring

/-- Step <1>14: the defect of the swap. -/
private theorem thermalDefect_swap {X B : E →L[ℂ] E} {k : ℕ} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hi : Function.Injective X) (hX : X e₀ = e₀ ∧ X e₁ = (Real.exp (-(k : ℝ)) : ℂ) • e₁)
    (hB0 : B e₀ = e₁) (hB1 : B e₁ = e₀) {δ : ℝ} (hδ : 0 < δ) :
    thermalDefect X δ B = 2 * (1 + Real.exp (-(k : ℝ))) * (1 - Real.sinc (δ * k)) := by
  rw [thermalDefect_eq_sum X h0 h1 hi (EuclideanSpace.basisFun (Fin 2) ℂ)
    ![1, Real.exp (-(k : ℝ))] ?_ B δ hδ]
  · simp only [Fin.sum_univ_two, EuclideanSpace.basisFun_apply, hB0, hB1]
    simp [EuclideanSpace.inner_single_left]
    ring
  · intro a
    fin_cases a
    · simpa using hX.1
    · simpa using hX.2

/-- Step <1>15. -/
private theorem tendsto_sinc_mul_natCast {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k : ℕ ↦ Real.sinc (δ * k)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ (δ * (k : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).inv_tendsto_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hpos : 0 < δ * (k : ℝ) := mul_pos hδ (Nat.cast_pos.2 hk)
  rw [Real.sinc_of_ne_zero hpos.ne', norm_div, Real.norm_of_nonneg hpos.le, inv_eq_one_div]
  gcongr
  exact Real.abs_sin_le_one _

/-- The swap on `ℂ²` with the heats `diag(1, e^{-k})`. These form a heat limit with limit heat `1`
on `ℂ`, and the constant, hence bounded, family of the swap has weak limit `0`. The vacuum two-point
function is `e^{ik(s - t)}`, so it is `1` at equal times, but it tends to `0` against every
integrable function of the two times. The thermal defect tends to `2` at every time scale, so the
swap is not thermally continuous. `module: growing-gap-swap.example` -/
theorem exists_growingGapSwap :
    ∃ (X : ℕ → E →L[ℂ] E) (B : E →L[ℂ] E)
      (P : HeatLimit (atTop : Filter ℕ) (fun _ : ℕ ↦ E) E ℂ),
      (∀ k : ℕ, X k e₀ = e₀ ∧ X k e₁ = (Real.exp (-(k : ℝ)) : ℂ) • e₁) ∧
      B e₀ = e₁ ∧ B e₁ = e₀ ∧
      (∀ k, P.heat k = X k) ∧ P.limitHeat = 1 ∧ (∀ k, P.emb k = LinearIsometry.id) ∧
      (∀ z : ℂ, P.limitEmb z = z • e₀) ∧
      P.HasWeakLimit (fun _ ↦ B) 0 ∧
      (∀ (k : ℕ) (s t : ℝ),
        ⟪e₀, (timeTranslate (X k) t B ∘L timeTranslate (X k) s B) e₀⟫_ℂ =
          Complex.exp (Complex.I * k * (s - t))) ∧
      (∀ g : ℝ × ℝ → ℂ, Tendsto (fun k : ℕ ↦
        ∫ p : ℝ × ℝ, g p * Complex.exp (Complex.I * k * (p.2 - p.1))) atTop (𝓝 0)) ∧
      (∀ δ : ℝ, 0 < δ → Tendsto (fun k : ℕ ↦ thermalDefect (X k) δ B) atTop (𝓝 2)) ∧
      ¬ P.ThermallyContinuous (fun _ ↦ B) := by
  choose X hX h0 h1 hi using fun k : ℕ ↦
    exists_heat (Real.exp_pos (-(k : ℝ))) (Real.exp_le_one_iff.2 (neg_nonpos.2 k.cast_nonneg))
  obtain ⟨B, hB0, hB1, hBa⟩ := exists_swap
  obtain ⟨P, hP, hP1, hj, hJ⟩ := exists_heatLimit hX h0 h1 hi
  have hdef (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun k : ℕ ↦ thermalDefect (X k) δ B) atTop (𝓝 2) := by
    simp_rw [fun k ↦ thermalDefect_swap (h0 k) (h1 k) (hi k) (hX k) hB0 hB1 hδ]
    simpa using ((tendsto_exp_neg_natCast.const_add 1).const_mul 2).mul
      ((tendsto_sinc_mul_natCast hδ).const_sub 1)
  refine ⟨X, B, P, hX, hB0, hB1, hP, hP1, hj, hJ, hasWeakLimit_swap hB0 P hj hJ,
    fun k s t ↦ inner_timeTranslate_swap (h0 k) (hX k) hB0 hB1 s t, tendsto_integral_exp_gap,
    hdef, fun hc ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, h⟩ := hc 1 one_pos
  have hδ : 0 < δ₀ / 2 := half_pos hδ₀
  have hle := h (δ₀ / 2) ⟨hδ, half_lt_self hδ₀⟩
  simp only [hP, hBa] at hle
  have := le_of_tendsto ((hdef _ hδ).add (hdef _ hδ)) hle
  norm_num at this

end CftAnyons
