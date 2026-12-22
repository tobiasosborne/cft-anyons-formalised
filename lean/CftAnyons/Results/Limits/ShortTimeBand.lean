/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StripUnitary
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CftAnyons.ForMathlib.FourierDilation
import CftAnyons.ForMathlib.LoewnerForm
import CftAnyons.ForMathlib.OperatorExponential
import CftAnyons.ForMathlib.SpectralMultiplierBounds
import CftAnyons.ForMathlib.UnitaryExponential
import CftAnyons.ForMathlib.UnitaryIntertwining
import CftAnyons.Results.Limits.OutputWords
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Short time averages see only the low band

A stage Hamiltonian `B` has an invariant low band on which it is close to a cutoff Hamiltonian
`Q`, and `Q` restricted to a code is the limit dynamics. Above the band and off the code both are at
least `g`. Then averages over times of order `η` with `η g` large and `η ≤ 1` agree with those of
the limit dynamics. The error does not depend on the norms or the dimensions of the operators: no
polar step is used, only the Duhamel estimate for the unitaries on the whole band.
-/

@[expose] public section

open ContinuousLinearMap Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace CftAnyons

/-- Steps <1>1 and <1>2: the constants, which depend on `f` and `ρ` only. -/
private theorem exists_constants {f : ℝ → ℂ} (hf : Integrable f) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε S : ℝ, 0 < ε ∧ 0 < S ∧
      (∀ y, S ≤ y → ‖∫ t, f t * Complex.exp (-(t * (-y : ℝ)) * Complex.I)‖ ≤ ρ / 4) ∧
      ∫ u, ‖f u‖ * min 2 (ε * |u|) ≤ ρ / 4 ∧ 2 * ε * ∫ u, ‖f u‖ ≤ ρ / 4 := by
  have hρ4 : 0 < ρ / 4 := by positivity
  obtain ⟨a, ha⟩ := eventually_atBot.1 (((tendsto_integral_mul_exp_cocompact f).mono_left
    atBot_le_cocompact).eventually (Metric.closedBall_mem_nhds 0 hρ4))
  have hc : Continuous fun ε : ℝ ↦ ∫ u, ‖f u‖ * min 2 (|ε| * |u|) := by
    refine continuous_of_dominated (bound := fun u ↦ ‖f u‖ * 2) (fun ε ↦
      hf.norm.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun ε ↦ .of_forall fun u ↦ ?_) (hf.norm.mul_const 2) (.of_forall fun u ↦ by fun_prop)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∫ u, ‖f u‖ * min 2 (|ε| * |u|) < ρ / 4 :=
    hc.continuousAt.eventually_lt_const (by simpa using hρ4)
  have h2 : ∀ᶠ ε : ℝ in 𝓝 0, 2 * ε * ∫ u, ‖f u‖ < ρ / 4 :=
    (by fun_prop : Continuous fun ε : ℝ ↦ 2 * ε * ∫ u, ‖f u‖).continuousAt.eventually_lt_const
      (by simpa using hρ4)
  obtain ⟨ε, ⟨h3, h4⟩, hε⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  rw [abs_of_pos hε] at h3
  refine ⟨ε, max 1 (-a), hε, zero_lt_one.trans_le (le_max_left _ _), fun y hy ↦ ?_, h3.le, h4.le⟩
  simpa using ha (-y) (by linarith [le_max_right 1 (-a)])

section Average

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

/-- The operator average of `exp (i t T)` with the weight `η⁻¹ f (t / η)`. -/
private noncomputable def avg (f : ℝ → ℂ) (η : ℝ) (T : Z →L[ℂ] Z) : Z →L[ℂ] Z :=
  ∫ t : ℝ, ((η : ℂ)⁻¹ * f (t / η)) • NormedSpace.exp (((t : ℂ) * Complex.I) • T)

private theorem integrable_avg {f : ℝ → ℂ} (hf : Integrable f) (η : ℝ) {T : Z →L[ℂ] Z}
    (hT : IsSelfAdjoint T) : Integrable fun t : ℝ ↦
      ((η : ℂ)⁻¹ * f (t / η)) • NormedSpace.exp (((t : ℂ) * Complex.I) • T) :=
  hf.dilation_smul η (NormedSpace.continuous_exp_I_smul T) fun t ↦
    NormedSpace.norm_exp_I_smul_le_one hT t

private theorem avg_apply {f : ℝ → ℂ} (hf : Integrable f) (η : ℝ) {T : Z →L[ℂ] Z}
    (hT : IsSelfAdjoint T) (x : Z) : avg f η T x =
      ∫ t : ℝ, ((η : ℂ)⁻¹ * f (t / η)) • NormedSpace.exp (((t : ℂ) * Complex.I) • T) x :=
  ContinuousLinearMap.integral_apply (integrable_avg hf η hT) x

/-- Step <1>5: an average is small on an invariant subspace of high energy. -/
private theorem norm_avg_le [FiniteDimensional ℂ Z] {f : ℝ → ℂ} (hf : Integrable f) {η : ℝ}
    (hη : 0 < η) {T : Z →L[ℂ] Z} (hT : IsSelfAdjoint T) (N : Submodule ℂ Z)
    (hN : ∀ x ∈ N, T x ∈ N) {g S r : ℝ} (hr : 0 ≤ r) (hS : S ≤ η * g)
    (hF : ∀ y, S ≤ y → ‖∫ t, f t * Complex.exp (-(t * (-y : ℝ)) * Complex.I)‖ ≤ r)
    (hg : ∀ x ∈ N, g * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re) {x : Z} (hx : x ∈ N) :
    ‖avg f η T x‖ ≤ r * ‖x‖ := by
  let F (q : ℝ) : ℂ := ∫ t, f t * Complex.exp (-(t * (-(η * q) : ℝ)) * Complex.I)
  have h1 : avg f η T = cfc (fun z : ℂ ↦ F z.re) T := by
    let b := hT.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ Z) rfl
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    let q := hT.isSymmetric.eigenvalues rfl i
    have hb : T (b i) = (q : ℂ) • b i := hT.isSymmetric.apply_eigenvectorBasis rfl i
    change avg f η T (b i) = cfc (fun z : ℂ ↦ F z.re) T (b i)
    rw [cfc_re_apply_eigenvector hT F hb, avg_apply hf η hT]
    have h2 (t : ℝ) : ((η : ℂ)⁻¹ * f (t / η)) • NormedSpace.exp (((t : ℂ) * Complex.I) • T) (b i) =
        ((η : ℂ)⁻¹ * f (t / η) * Complex.exp (-(t * (-q : ℝ)) * Complex.I)) • b i := by
      rw [exp_apply_of_apply_eq_smul _ _ (((t : ℂ) * Complex.I) * q)
        (by rw [smul_apply, hb, smul_smul]), ← Complex.exp_eq_exp_ℂ, smul_smul]
      congr 3
      push_cast
      ring
    simp only [h2]
    rw [integral_smul_const, integral_inv_mul_comp_div_mul_exp f hη (-q)]
    simp only [F, mul_neg]
  let P := N.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection
  have hPT : P ∘L T ∘L P = T ∘L P := by
    ext v
    exact Submodule.starProjection_eq_self_iff.2 (hN _ (N.starProjection_apply_mem v))
  have hc : Commute T P := by
    have h2 := congrArg star hPT
    change star (P * (T * P)) = star (T * P) at h2
    rw [star_mul, star_mul, hP.isSelfAdjoint.star_eq, hT.star_eq] at h2
    change T * P = P * T
    rw [← h2, mul_assoc]
    exact hPT.symm
  have hgap : g • P ≤ P ∘L T ∘L P := by
    rw [hPT]
    refine le_of_re_inner_le (isSelfAdjoint_real_smul g hP.isSelfAdjoint)
      (hT.commute_iff hP.isSelfAdjoint |>.1 hc) fun v ↦ ?_
    have hv (w : Z) (hw : w ∈ N) : ⟪v, w⟫_ℂ = ⟪P v, w⟫_ℂ := by
      have h3 := N.starProjection_isSymmetric v w
      change ⟪P v, w⟫_ℂ = ⟪v, N.starProjection w⟫_ℂ at h3
      rw [Submodule.starProjection_eq_self_iff.2 hw] at h3
      exact h3.symm
    rw [re_inner_real_smul_apply, comp_apply, hv _ (N.starProjection_apply_mem v),
      hv _ (hN _ (N.starProjection_apply_mem v)), inner_self_eq_norm_sq]
    exact hg _ (N.starProjection_apply_mem v)
  have h3 := norm_cfc_comp_complement_le hT hP hc hr hgap F fun q hq ↦
    hF _ (hS.trans (mul_le_mul_of_nonneg_left hq hη.le))
  have h4 := le_of_opNorm_le _ h3 x
  rwa [← h1, comp_apply, Submodule.starProjection_eq_self_iff.2 hx] at h4

end Average

section Band

variable {E' 𝒳 H : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
  [NormedAddCommGroup 𝒳] [InnerProductSpace ℂ 𝒳] [CompleteSpace 𝒳]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace E'] [CompleteSpace 𝒳] in
/-- Step <1>7: on the band `B` is close to `Q` in norm, since the band is invariant. -/
private theorem norm_comp_sub_le {B : E' →L[ℂ] E'} {Q : 𝒳 →L[ℂ] 𝒳} {W : 𝒳 →ₗᵢ[ℂ] E'} {ε : ℝ}
    (hε : 0 ≤ ε) (hW : ∀ x, B (W x) ∈ LinearMap.range W.toLinearMap)
    (hBQ : ∀ x y, ‖⟪W x, B (W y)⟫_ℂ - ⟪x, Q y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) :
    ‖B ∘L W.toContinuousLinearMap - W.toContinuousLinearMap ∘L Q‖ ≤ ε := by
  refine opNorm_le_bound _ hε fun y ↦ ?_
  obtain ⟨z, hz⟩ := hW y
  change W z = B (W y) at hz
  change ‖B (W y) - W (Q y)‖ ≤ _
  rw [← hz, ← map_sub, W.norm_map]
  have h1 := hBQ (z - Q y) y
  rw [← hz, W.inner_map_map, ← inner_sub_right, inner_self_eq_norm_sq_to_K, norm_pow] at h1
  simp only [Complex.coe_algebraMap, Complex.norm_real, norm_norm] at h1
  rcases (norm_nonneg (z - Q y)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    linarith [h1, sq (‖z - Q y‖)]

/-- Steps <1>8 and <1>9: on the band the averages of `B` and `Q` agree by the Duhamel estimate. -/
private theorem norm_avg_comp_sub_le {f : ℝ → ℂ} (hf : Integrable f) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) {B : E' →L[ℂ] E'} (hB : IsSelfAdjoint B) {Q : 𝒳 →L[ℂ] 𝒳} (hQ : IsSelfAdjoint Q)
    {W : 𝒳 →L[ℂ] E'} (hW : ‖W‖ ≤ 1) {ε : ℝ} (hBQ : ‖B ∘L W - W ∘L Q‖ ≤ ε) (x : 𝒳) :
    ‖avg f η B (W x) - W (avg f η Q x)‖ ≤ (∫ u, ‖f u‖ * min 2 (ε * |u|)) * ‖x‖ := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hBQ
  have h1 (t : ℝ) : ‖NormedSpace.exp (((t : ℂ) * Complex.I) • B) ∘L W -
      W ∘L NormedSpace.exp (((t : ℂ) * Complex.I) • Q)‖ ≤ min 2 (ε * |t|) := by
    refine le_min ?_ ?_
    · refine (norm_sub_le _ _).trans ((add_le_add (opNorm_comp_le _ _)
        (opNorm_comp_le _ _)).trans ?_)
      have h2 := mul_le_mul (NormedSpace.norm_exp_I_smul_le_one hB t) hW (norm_nonneg _) zero_le_one
      have h3 := mul_le_mul hW (NormedSpace.norm_exp_I_smul_le_one hQ t) (norm_nonneg _) zero_le_one
      linarith
    · have h2 := norm_exp_comp_sub_comp_exp_le Q B W hQ hB (-t)
      rw [Complex.ofReal_neg, neg_neg, abs_neg] at h2
      rw [mul_comm ε]
      exact h2.trans (mul_le_mul_of_nonneg_left hBQ (abs_nonneg _))
  have hi1 : Integrable fun t : ℝ ↦
      ((η : ℂ)⁻¹ * f (t / η)) • NormedSpace.exp (((t : ℂ) * Complex.I) • B) (W x) :=
    (hf.dilation_smul η ((ContinuousLinearMap.apply ℂ E' (W x)).continuous.comp
    (NormedSpace.continuous_exp_I_smul B)) fun t ↦
      le_of_opNorm_le _ (NormedSpace.norm_exp_I_smul_le_one hB t) (W x))
  have hi2 : Integrable fun t : ℝ ↦
      ((η : ℂ)⁻¹ * f (t / η)) • NormedSpace.exp (((t : ℂ) * Complex.I) • Q) x :=
    (hf.dilation_smul η ((ContinuousLinearMap.apply ℂ 𝒳 x).continuous.comp
    (NormedSpace.continuous_exp_I_smul Q)) fun t ↦
      le_of_opNorm_le _ (NormedSpace.norm_exp_I_smul_le_one hQ t) x)
  have hint : Integrable fun u ↦ ‖f u‖ * min 2 (ε * |u|) :=
    hf.norm.mul_bdd (c := 2) (by fun_prop : Continuous _).aestronglyMeasurable
      (.of_forall fun u ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact min_le_left _ _)
  have hint' : Integrable fun t ↦ ‖(η : ℂ)⁻¹ * f (t / η)‖ * min 2 (ε * |t|) :=
    (hf.inv_mul_comp_div η).norm.mul_bdd (c := 2) (by fun_prop : Continuous _).aestronglyMeasurable
      (.of_forall fun u ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact min_le_left _ _)
  have h3 : ∫ t, ‖(η : ℂ)⁻¹ * f (t / η)‖ * min 2 (ε * |t|) ≤ ∫ u, ‖f u‖ * min 2 (ε * |u|) := by
    rw [integral_norm_inv_mul_comp_div_mul f (fun t ↦ min 2 (ε * |t|)) hη]
    refine integral_mono_of_nonneg (.of_forall fun u ↦ by positivity) hint (.of_forall fun u ↦ ?_)
    refine mul_le_mul_of_nonneg_left (min_le_min_left _ (mul_le_mul_of_nonneg_left ?_ hε))
      (norm_nonneg _)
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_left (abs_nonneg _) hη1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (norm_nonneg x))
  rw [avg_apply hf η hB, avg_apply hf η hQ, ← W.integral_comp_comm hi2,
    ← integral_sub hi1 (W.integrable_comp hi2), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hint'.mul_const _) (.of_forall fun t ↦ ?_)
  rw [map_smul, ← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_opNorm_le _ (h1 t) x) (norm_nonneg _)

/-- Step <1>11: the complement of the code is invariant under `Q`, because the code is under its
unitaries. -/
private theorem adjoint_apply_eq_zero {Q : 𝒳 →L[ℂ] 𝒳} (hQ : IsSelfAdjoint Q) {E : H →L[ℂ] 𝒳}
    {U : ℝ → H →L[ℂ] H}
    (hQE : ∀ t : ℝ, NormedSpace.exp (((t : ℂ) * Complex.I) • Q) ∘L E = E ∘L U t) {y : 𝒳}
    (hy : adjoint E y = 0) : adjoint E (Q y) = 0 := by
  have h1 (t : ℝ) : adjoint E (NormedSpace.exp (t • Complex.I • Q) y) = 0 := by
    let _ : NormedAlgebra ℚ (𝒳 →L[ℂ] 𝒳) := .restrictScalars ℚ ℂ _
    have h2 : adjoint (NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • Q)) =
        NormedSpace.exp (t • Complex.I • Q) := by
      rw [← star_eq_adjoint, NormedSpace.star_exp, star_smul, hQ.star_eq,
        RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      simp
    have h3 := DFunLike.congr_fun (congrArg adjoint (hQE (-t))) y
    rw [adjoint_comp, adjoint_comp, h2] at h3
    change adjoint E (NormedSpace.exp (t • Complex.I • Q) y) = adjoint (U (-t)) (adjoint E y) at h3
    rw [h3, hy, map_zero]
  let l : (𝒳 →L[ℂ] 𝒳) →L[ℝ] H :=
    (adjoint E ∘L ContinuousLinearMap.apply ℂ 𝒳 y).restrictScalars ℝ
  have h4 := l.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • Q) (0 : ℝ))
  have h5 : (l ∘ fun t : ℝ ↦ NormedSpace.exp (t • Complex.I • Q)) = fun _ ↦ 0 := funext h1
  rw [h5] at h4
  have h6 := h4.unique (hasDerivAt_const (0 : ℝ) (0 : H))
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h6
  change adjoint E ((Complex.I • Q) y) = 0 at h6
  rw [smul_apply, map_smul] at h6
  exact (smul_eq_zero.1 h6).resolve_left Complex.I_ne_zero

/-- Step <1>13: the averages of the limit dynamics for two close comparisons. -/
private theorem norm_strip_average_sub_le {f : ℝ → ℂ} (hf : Integrable f) {η : ℝ} (hη : 0 < η)
    {X : H →L[ℂ] H} (h0 : 0 ≤ X) (h1 : X ≤ 1) (hinj : Function.Injective X) {V Λ : H →L[ℂ] E'}
    (hV : ‖V‖ ≤ 1) (hΛ : ‖Λ‖ ≤ 1) {ε : ℝ} (hVΛ : ‖V - Λ‖ ≤ ε) (φ : E') :
    ‖V (∫ t : ℝ, ((η : ℂ)⁻¹ * f (t / η)) • stripUnitary X t (adjoint V φ)) -
      Λ (∫ t : ℝ, ((η : ℂ)⁻¹ * f (t / η)) • stripUnitary X t (adjoint Λ φ))‖ ≤
      2 * ε * (∫ u, ‖f u‖) * ‖φ‖ := by
  have hi (ξ : H) := hf.dilation_smul η (continuous_stripUnitary_apply X h0 h1 hinj ξ) fun t ↦
    (norm_stripUnitary_apply X h0 h1 hinj t ξ).le
  have hn (ξ : H) := norm_integral_dilation_smul_le hf hη (c := fun t ↦ stripUnitary X t ξ) fun t ↦
    (norm_stripUnitary_apply X h0 h1 hinj t ξ).le
  have hf0 : 0 ≤ ∫ u, ‖f u‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hε : 0 ≤ ε := (norm_nonneg _).trans hVΛ
  have hadj (Y : H →L[ℂ] E') {c : ℝ} (hY : ‖Y‖ ≤ c) : ‖adjoint Y φ‖ ≤ c * ‖φ‖ :=
    le_of_opNorm_le _ ((adjoint.norm_map Y).trans_le hY) φ
  set I : H → H := fun ξ ↦ ∫ t : ℝ, ((η : ℂ)⁻¹ * f (t / η)) • stripUnitary X t ξ with hI
  have hsub : I (adjoint V φ) - I (adjoint Λ φ) = I (adjoint (V - Λ) φ) := by
    simp only [hI]
    rw [← integral_sub (hi _) (hi _)]
    simp only [← smul_sub, ← map_sub, ← sub_apply]
  change ‖V (I (adjoint V φ)) - Λ (I (adjoint Λ φ))‖ ≤ _
  have he : V (I (adjoint V φ)) - Λ (I (adjoint Λ φ)) =
      (V - Λ) (I (adjoint V φ)) + Λ (I (adjoint (V - Λ) φ)) := by
    rw [← hsub, map_sub, sub_apply]; abel
  rw [he]
  have h2 := (le_of_opNorm_le _ hVΛ (I (adjoint V φ))).trans (mul_le_mul_of_nonneg_left
    ((hn _).trans (mul_le_mul_of_nonneg_left (hadj V hV) hf0)) hε)
  have h3 := (le_of_opNorm_le _ hΛ (I (adjoint (V - Λ) φ))).trans (mul_le_mul_of_nonneg_left
    ((hn _).trans (mul_le_mul_of_nonneg_left (hadj _ hVΛ) hf0)) zero_le_one)
  refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans_eq ?_)
  ring

end Band

/-- Averages over times of order `η` of a stage dynamics `B` agree up to `ρ` with those of the limit
dynamics `stripUnitary X`, if `B` is `ε`-close on an invariant band `W` to a cutoff Hamiltonian `Q`
that restricts to the limit dynamics on the code `E`, both are at least `g` elsewhere, and
`S ≤ η g`, `η ≤ 1`. The constants `ε` and `S` depend on `f` and `ρ` only.
`module: short-time-band.band` -/
theorem exists_norm_average_sub_le {f : ℝ → ℂ} (hf : Integrable f) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε S : ℝ, 0 < ε ∧ 0 < S ∧ ∀ {E' 𝒳 H : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
      [FiniteDimensional ℂ E'] [CompleteSpace E'] [NormedAddCommGroup 𝒳] [InnerProductSpace ℂ 𝒳]
      [FiniteDimensional ℂ 𝒳] [CompleteSpace 𝒳] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H]
      (B : E' →L[ℂ] E') (_ : IsSelfAdjoint B) (Q : 𝒳 →L[ℂ] 𝒳) (_ : IsSelfAdjoint Q)
      (W : 𝒳 →ₗᵢ[ℂ] E') (_ : ∀ x, B (W x) ∈ LinearMap.range W.toLinearMap)
      (_ : ∀ x y, ‖⟪W x, B (W y)⟫_ℂ - ⟪x, Q y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖)
      (X : H →L[ℂ] H) (_ : 0 ≤ X) (_ : X ≤ 1) (_ : Function.Injective X)
      (E : H →L[ℂ] 𝒳) (_ : IsStarProjection (adjoint E ∘L E))
      (_ : ∀ t : ℝ, NormedSpace.exp (((t : ℂ) * Complex.I) • Q) ∘L E = E ∘L stripUnitary X t)
      (Λ : H →L[ℂ] E') (_ : ‖Λ‖ ≤ 1) (_ : ‖W.toContinuousLinearMap ∘L E - Λ‖ ≤ ε)
      (g : ℝ) (_ : ∀ x, adjoint E x = 0 → g * ‖x‖ ^ 2 ≤ (⟪x, Q x⟫_ℂ).re)
      (_ : ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ, g * ‖x‖ ^ 2 ≤ (⟪x, B x⟫_ℂ).re)
      (η : ℝ) (_ : 0 < η) (_ : η ≤ 1) (_ : S ≤ η * g) (φ : E'),
      ‖(∫ t : ℝ, ((η : ℂ)⁻¹ * f (t / η)) • NormedSpace.exp (((t : ℂ) * Complex.I) • B) φ) -
        Λ (∫ t : ℝ, ((η : ℂ)⁻¹ * f (t / η)) • stripUnitary X t (adjoint Λ φ))‖ ≤ ρ * ‖φ‖ := by
  obtain ⟨ε, S, hε, hS, hF, hb, hc⟩ := exists_constants hf hρ
  refine ⟨ε, S, hε, hS, ?_⟩
  intro E' 𝒳 H _ _ _ _ _ _ _ _ _ _ _ B hB Q hQ W hW hBQ X h0 h1 hinj E hE hQE Λ hΛ hWE g hgQ hgB
    η hη hη1 hSη φ
  have hρ4 : 0 ≤ ρ / 4 := by positivity
  set V := W.toContinuousLinearMap with hV
  have hV1 : ‖V‖ ≤ 1 := W.norm_toContinuousLinearMap_le
  have hVV (z : 𝒳) : adjoint V (V z) = z := ext_inner_left ℂ fun w ↦ by
    rw [adjoint_inner_right]; exact W.inner_map_map _ _
  obtain ⟨hEp, hEE, hE1⟩ := partial_isometry_support hE rfl
  set x := adjoint V φ with hx
  have hxn : ‖x‖ ≤ ‖φ‖ :=
    (le_of_opNorm_le _ ((adjoint.norm_map V).trans_le hV1) φ).trans_eq (one_mul _)
  -- off the band
  have s1 : ‖avg f η B (φ - V x)‖ ≤ ρ / 4 * ‖φ‖ := by
    have hmem : φ - V x ∈ (LinearMap.range W.toLinearMap)ᗮ := by
      rintro _ ⟨z, rfl⟩
      change ⟪V z, φ - V x⟫_ℂ = 0
      rw [← adjoint_inner_right, map_sub, hVV, sub_self, inner_zero_right]
    have hφ : ‖φ - V x‖ ≤ ‖φ‖ := by
      have h2 : ⟪φ - V x, V x⟫_ℂ = 0 :=
        inner_eq_zero_symm.1 (hmem _ ⟨x, rfl⟩)
      have h3 := norm_add_sq (𝕜 := ℂ) (φ - V x) (V x)
      rw [sub_add_cancel, h2, map_zero, mul_zero, add_zero] at h3
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖V x‖])
    refine (norm_avg_le hf hη hB _ (fun ψ hψ ↦ ?_) hρ4 hSη hF hgB hmem).trans
      (mul_le_mul_of_nonneg_left hφ hρ4)
    rintro _ ⟨z, rfl⟩
    have h2 := isSelfAdjoint_iff_isSymmetric.1 hB (W z) ψ
    change ⟪W z, B ψ⟫_ℂ = 0
    exact h2.symm.trans (hψ _ (hW z))
  -- on the band
  have s2 : ‖avg f η B (V x) - V (avg f η Q x)‖ ≤ ρ / 4 * ‖φ‖ :=
    (norm_avg_comp_sub_le hf hη hη1 hB hQ hV1 (norm_comp_sub_le hε.le hW hBQ) x).trans
      (mul_le_mul hb hxn (norm_nonneg _) hρ4)
  -- off the code
  have s3 : ‖V (avg f η Q (x - E (adjoint E x)))‖ ≤ ρ / 4 * ‖φ‖ := by
    have hEQ (y : 𝒳) (hy : adjoint E y = 0) := adjoint_apply_eq_zero hQ hQE hy
    have hmem : adjoint E (x - E (adjoint E x)) = 0 := by
      have h2 := congrArg adjoint hEp
      rw [adjoint_comp, adjoint_comp, adjoint_adjoint] at h2
      rw [map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun h2 x).symm
    have hn : ‖x - E (adjoint E x)‖ ≤ ‖x‖ :=
      (le_of_opNorm_le _ ((hEE.one_sub).norm_le) x).trans_eq (one_mul _)
    rw [show ‖V _‖ = ‖_‖ from W.norm_map _]
    exact (norm_avg_le hf hη hQ (adjoint E).ker (fun y hy ↦ hEQ y hy) hρ4 hSη hF
      (fun y hy ↦ hgQ y hy) hmem).trans (mul_le_mul_of_nonneg_left (hn.trans hxn) hρ4)
  -- on the code
  have hi (ξ : H) := hf.dilation_smul η (continuous_stripUnitary_apply X h0 h1 hinj ξ) fun t ↦
    (norm_stripUnitary_apply X h0 h1 hinj t ξ).le
  have s4 : V (avg f η Q (E (adjoint E x))) = (V ∘L E) (∫ t : ℝ, ((η : ℂ)⁻¹ * f (t / η)) •
      stripUnitary X t (adjoint (V ∘L E) φ)) := by
    rw [comp_apply, ← E.integral_comp_comm (hi _), avg_apply hf η hQ, adjoint_comp]
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [map_smul]
    exact congrArg _ (DFunLike.congr_fun (hQE t) (adjoint E x))
  have s5 := (norm_strip_average_sub_le hf hη h0 h1 hinj
    ((opNorm_comp_le V E).trans
      ((mul_le_mul hV1 hE1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))) hΛ hWE φ).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg φ))
  rw [← s4] at s5
  rw [← avg_apply hf η hB]
  set R := Λ (∫ t : ℝ, ((η : ℂ)⁻¹ * f (t / η)) • stripUnitary X t (adjoint Λ φ))
  have he : avg f η B φ - R = avg f η B (φ - V x) + (avg f η B (V x) - V (avg f η Q x)) +
      V (avg f η Q (x - E (adjoint E x))) + (V (avg f η Q (E (adjoint E x))) - R) := by
    simp only [map_sub]; abel
  rw [he]
  refine norm_add₄_le.trans ?_
  linarith

end CftAnyons
