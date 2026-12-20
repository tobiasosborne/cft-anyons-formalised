/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SmearedProbe
public import CftAnyons.ForMathlib.CfcVanishingSplit
public import CftAnyons.ForMathlib.FiniteRankWeakLimit
public import CftAnyons.Results.Limits.ExtendedTraceNorm
public import CftAnyons.Results.Limits.HeatBands
public import CftAnyons.Results.Limits.SmearedProbe
public import CftAnyons.Results.Limits.StripGeneratorCalculus

/-! # The multiplier of a time smearing on one space

Two facts about one heat `X` of finite extended trace norm. A continuous function of `X` that
vanishes at `0` turns a bounded weakly convergent family into a norm convergent one. On a vector
that the unitary group of `X` moves nearly by the phase of an energy `E`, a time smearing is nearly
its multiplier at `E` after the probe.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Step <1>4: a function of the heat that vanishes at `0` turns a bounded weakly convergent family
into a norm convergent one. `module: smeared-convergence.convergence` -/
theorem tendsto_cfc_apply_of_tendsto_inner {ι : Type*} {l : Filter ι} {X : H →L[ℂ] H}
    (h0 : 0 ≤ X) (h1 : X ≤ 1) (hT : extendedTraceNorm X ≠ ⊤) {φ : ℂ → ℂ} (hφ : Continuous φ)
    (hφ0 : φ 0 = 0) {w : ι → H} {w₀ : H} {m : ℝ} (hm : ∀ i, ‖w i‖ ≤ m)
    (hw : ∀ η, Tendsto (fun i ↦ ⟪η, w i⟫_ℂ) l (𝓝 ⟪η, w₀⟫_ℂ)) :
    Tendsto (fun i ↦ cfc φ X (w i)) l (𝓝 (cfc φ X w₀)) := by
  have : IsStarNormal X := (IsSelfAdjoint.of_nonneg h0).isStarNormal
  rw [Metric.tendsto_nhds]
  intro ε hε
  set m' : ℝ := |m| + ‖w₀‖
  have hm'0 : 0 ≤ m' := by positivity
  have hm' (i : ι) : ‖w i - w₀‖ ≤ m' :=
    (norm_sub_le _ _).trans (add_le_add_left ((hm i).trans (le_abs_self m)) _)
  set ε₁ : ℝ := ε / (3 * (m' + 1)) with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₁m : ε₁ * m' < ε / 3 := by
    have : ε₁ * (m' + 1) = ε / 3 := by rw [hε₁def]; field_simp
    linarith
  obtain ⟨A, R, hAR, hR⟩ := X.exists_cfc_eq_mul_add_of_map_zero hφ hφ0 hε₁
  obtain ⟨s, hs, hreg, htail⟩ :=
    exists_extendedTraceNorm_tail_lt X h0 h1 hT (ε₁ / (‖A‖ + 1)) (by positivity)
  set Q := energyBand X s
  have hXQ : ‖X ∘L (1 - Q)‖ < ε₁ / (‖A‖ + 1) := by
    have := (extendedTraceNorm_isNorm 0 (X ∘L (1 - Q)) 0).1.trans_lt htail
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at this
  have hAXQ : ‖A ∘L X ∘L (1 - Q)‖ ≤ ε₁ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hXQ.le (norm_nonneg _)).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg A]
  have := (finite_spectrum_of_extendedTraceNorm X h0 h1 hT s hs.1).2 hreg
  have hQ := (A ∘L X).continuous.continuousAt.tendsto.comp (Q.tendsto_apply_of_tendsto_inner hw)
  filter_upwards [Metric.tendsto_nhds.mp hQ (ε / 3) (by positivity)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have e0 : cfc φ X (w i) - cfc φ X w₀ =
      ((A ∘L X) (Q (w i)) - (A ∘L X) (Q w₀)) + (A ∘L X ∘L (1 - Q)) (w i - w₀) +
        R (w i - w₀) := by
    rw [← map_sub, hAR, ← map_sub, ← map_sub]
    change A (X (w i - w₀)) + _ = A (X (Q (w i - w₀))) + A (X (w i - w₀ - Q (w i - w₀))) + _
    rw [← map_add, ← map_add, add_sub_cancel]
    rfl
  have e1 := ((A ∘L X ∘L (1 - Q)).le_of_opNorm_le hAXQ (w i - w₀)).trans
    (mul_le_mul_of_nonneg_left (hm' i) hε₁.le)
  have e2 := (R.le_of_opNorm_le hR (w i - w₀)).trans
    (mul_le_mul_of_nonneg_left (hm' i) hε₁.le)
  rw [e0]
  refine norm_add₃_le.trans_lt ?_
  simp only [Function.comp_apply] at hi
  linarith

/-- Step <1>7 <2>2: if the unitaries of `X` at the times `-t` act on `u` nearly by the phase of
energy `E`, then the smearing acts on `u` nearly as its multiplier after the probe.
`module: smeared-convergence.convergence` -/
theorem norm_smearedProbe_apply_sub_cfc_le (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (hT : extendedTraceNorm X ≠ ⊤) (C : H →L[ℂ] H) {N : ℝ}
    (hC : ‖C‖ ≤ N) {f : ℝ → ℂ} (hf : Integrable f) (E : ℝ) (g : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hg : ∀ y : Set.Icc (0 : ℝ) 1, 0 < (y : ℝ) →
      g y = ∫ t, f t * Complex.exp (-(t * (E + Real.log y)) * Complex.I))
    (u : H) {T ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ t ∈ Set.Icc (-T) T,
      ‖stripUnitary X (-t) u - Complex.exp (-(t * E) * Complex.I) • u‖ ≤ ε) :
    ‖smearedProbe X C f u - cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one g z.re) X (C u)‖ ≤
      N * ε * (∫ t, ‖f t‖) +
        2 * N * ‖u‖ * ∫ t, (Set.Icc (-T) T)ᶜ.indicator (fun t ↦ ‖f t‖) t := by
  have hN : 0 ≤ N := (norm_nonneg C).trans hC
  have hU (t : ℝ) (v : H) : ‖stripUnitary X t v‖ = ‖v‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary
      ((stripGenerator_isSelfAdjoint X h0 h1 hinj).2.2.2.2.2.2.2.1 t).2.2 v
  obtain ⟨hi, ha, -⟩ := smearedProbe_apply X h0 h1 hinj C f hf
  obtain ⟨hi', ha'⟩ := (smearedProbe_apply_eigenvector X h0 h1 hinj hT f hf E g hg).1 (C u)
  have hind := hf.norm.indicator (measurableSet_Icc (a := -T) (b := T)).compl
  rw [ha, ← ha', ← integral_sub (hi u) hi', ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hf.norm.const_mul _) (hind.const_mul _)]
  refine norm_integral_le_of_norm_le ((hf.norm.const_mul _).add (hind.const_mul _))
    (.of_forall fun t ↦ ?_)
  set e := Complex.exp (-(t * E) * Complex.I) with he
  have hen : ‖e‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (-(t * E))
    push_cast at this
    exact this
  have hdiff : f t • timeTranslate X t C u - (f t * e) • stripUnitary X t (C u) =
      f t • stripUnitary X t (C (stripUnitary X (-t) u - e • u)) := by
    rw [map_sub, map_sub, map_smul, map_smul, smul_sub, smul_smul]
    rfl
  rw [hdiff, norm_smul, hU]
  have hCv := C.le_of_opNorm_le hC (stripUnitary X (-t) u - e • u)
  by_cases ht : t ∈ Set.Icc (-T) T
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht), mul_zero, add_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hCv.trans (mul_le_mul_of_nonneg_left (hu t ht) hN)) (norm_nonneg _)
  · rw [Set.indicator_of_mem ht]
    have h2 : ‖stripUnitary X (-t) u - e • u‖ ≤ 2 * ‖u‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [hU, norm_smul, hen]
      ring
    have h3 := mul_le_mul_of_nonneg_left (hCv.trans (mul_le_mul_of_nonneg_left h2 hN))
      (norm_nonneg (f t))
    have h4 : 0 ≤ N * ε * ‖f t‖ := by positivity
    linarith

end CftAnyons
