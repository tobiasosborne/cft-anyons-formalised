/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SmearedProbe
public import CftAnyons.ForMathlib.CfcEigenvector
public import CftAnyons.ForMathlib.CfcFiniteSpectrum
public import CftAnyons.ForMathlib.CfcIsometryComp
public import CftAnyons.ForMathlib.ContinuousLinearMapBounds
public import CftAnyons.Results.Limits.ExtendedTraceNorm
public import CftAnyons.Results.Limits.HeatBands
public import CftAnyons.Results.Limits.OutputWords
public import CftAnyons.Results.Limits.StripGeneratorCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Function.L2Space

/-! # The time smearing of a probe

For an injective positive contraction `X`, a bounded operator `B` and an integrable function `f`,
the vectors `∫ t, f t • timeTranslate X t B ξ` define a bounded operator `smearedProbe X B f`. Its
adjoint is the smearing of the adjoint of `B` against the conjugate of `f`, it depends on `f` with
Lipschitz constant `‖B‖` in the `L¹` norm, and its time translates are continuous in norm.

If `X` has finite extended trace norm, then its eigenvectors span a dense subspace, and on an
eigenvector of energy `E` the smearing is a continuous function of `X` applied to `B ξ`. That
function is the Fourier transform of `f` at `E + log y`, and it extends by `0` to `y = 0`.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Group

private theorem stripUnitary_mem_unitary (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (t : ℝ) : stripUnitary X t ∈ unitary (H →L[ℂ] H) :=
  ((stripGenerator_isSelfAdjoint X h0 h1 hinj).2.2.2.2.2.2.2.1 t).2.2

private theorem stripUnitary_add (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (s t : ℝ) :
    stripUnitary X (s + t) = stripUnitary X s * stripUnitary X t :=
  (stripGenerator_isSelfAdjoint X h0 h1 hinj).2.2.2.2.2.2.2.2 s t

private theorem norm_stripUnitary_apply (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (t : ℝ) (v : H) : ‖stripUnitary X t v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (stripUnitary_mem_unitary X h0 h1 hinj t) v

/-- The adjoint of the strip unitary at time `t` is the one at time `-t`. -/
private theorem adjoint_stripUnitary (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (t : ℝ) :
    ContinuousLinearMap.adjoint (stripUnitary X t) = stripUnitary X (-t) := by
  have hadd := stripUnitary_add X h0 h1 hinj
  have hu := stripUnitary_mem_unitary X h0 h1 hinj
  have hzero : stripUnitary X 0 = 1 := by
    have h := Unitary.star_mul_self_of_mem (hu 0)
    have h' := hadd 0 0
    rw [add_zero] at h'
    calc stripUnitary X 0 = star (stripUnitary X 0) * stripUnitary X 0 * stripUnitary X 0 := by
          rw [h, one_mul]
      _ = 1 := by rw [mul_assoc, ← h', h]
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact left_inv_eq_right_inv (Unitary.star_mul_self_of_mem (hu t))
    (by rw [← hadd, add_neg_cancel, hzero])

private theorem norm_timeTranslate_apply_le (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (B : H →L[ℂ] H) (t : ℝ) (ξ : H) :
    ‖timeTranslate X t B ξ‖ ≤ ‖B‖ * ‖ξ‖ := by
  change ‖stripUnitary X t (B (stripUnitary X (-t) ξ))‖ ≤ _
  rw [norm_stripUnitary_apply X h0 h1 hinj, ← norm_stripUnitary_apply X h0 h1 hinj (-t) ξ]
  exact B.le_opNorm _

private theorem adjoint_timeTranslate (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (B : H →L[ℂ] H) (t : ℝ) :
    ContinuousLinearMap.adjoint (timeTranslate X t B) =
      timeTranslate X t (ContinuousLinearMap.adjoint B) := by
  simp only [timeTranslate, ContinuousLinearMap.adjoint_comp, adjoint_stripUnitary X h0 h1 hinj,
    neg_neg, ContinuousLinearMap.comp_assoc]

/-- Time translates are strongly continuous in the time. -/
private theorem continuous_timeTranslate_apply (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (B : H →L[ℂ] H) (ξ : H) :
    Continuous fun t : ℝ ↦ timeTranslate X t B ξ := by
  have hU := continuous_stripUnitary_apply X h0 h1 hinj
  let η : ℝ → H := fun t ↦ B (stripUnitary X (-t) ξ)
  have hη : Continuous η := B.continuous.comp ((hU ξ).comp continuous_neg)
  change Continuous fun t : ℝ ↦ stripUnitary X t (η t)
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero
    (g := fun t ↦ ‖η t - η s‖ + ‖stripUnitary X t (η s) - stripUnitary X s (η s)‖)
    (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ?_
  · rw [← norm_stripUnitary_apply X h0 h1 hinj t (η t - η s), map_sub,
      ← sub_add_sub_cancel (stripUnitary X t (η t)) (stripUnitary X t (η s))]
    exact norm_add_le _ _
  · have : Continuous fun t ↦
        ‖η t - η s‖ + ‖stripUnitary X t (η s) - stripUnitary X s (η s)‖ :=
      (hη.sub continuous_const).norm.add ((hU (η s)).sub continuous_const).norm
    simpa using this.tendsto s

end Group

section Integral

omit [CompleteSpace H] in
private theorem integrable_smul_of_norm_le {f : ℝ → ℂ} (hf : Integrable f) {c : ℝ → H}
    (hc : Continuous c) {M : ℝ} (hM : ∀ t, ‖c t‖ ≤ M) : Integrable fun t ↦ f t • c t :=
  hf.smul_bdd M hc.aestronglyMeasurable (.of_forall hM)

omit [CompleteSpace H] in
private theorem norm_integral_smul_le {f : ℝ → ℂ} (hf : Integrable f) {c : ℝ → H}
    {M : ℝ} (hM : ∀ t, ‖c t‖ ≤ M) : ‖∫ t, f t • c t‖ ≤ (∫ t, ‖f t‖) * M := by
  refine (norm_integral_le_of_norm_le (hf.norm.mul_const M) (.of_forall fun t ↦ ?_)).trans_eq
    (integral_mul_const _ _)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _)

omit [CompleteSpace H] in
/-- The integral of an integrable function against a bounded strongly continuous family of
operators is a bounded operator. -/
private theorem exists_integral_smul {f : ℝ → ℂ} (hf : Integrable f) {c : ℝ → H →L[ℂ] H}
    (hc : ∀ ξ, Continuous fun t ↦ c t ξ) {M : ℝ} (hM : ∀ t ξ, ‖c t ξ‖ ≤ M * ‖ξ‖) :
    ∃ W : H →L[ℂ] H, ∀ ξ, W ξ = ∫ t, f t • c t ξ := by
  have hi ξ := integrable_smul_of_norm_le hf (hc ξ) fun t ↦ hM t ξ
  refine ⟨LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∫ t, f t • c t ξ
      map_add' := fun ξ η ↦ by
        simp only [map_add, smul_add]
        exact integral_add (hi ξ) (hi η)
      map_smul' := fun a ξ ↦ by
        simp only [map_smul, smul_comm (f _) a, RingHom.id_apply]
        exact integral_smul a _ }
    ((∫ t, ‖f t‖) * M) fun ξ ↦ ?_, fun ξ ↦ rfl⟩
  rw [mul_assoc]
  exact norm_integral_smul_le hf fun t ↦ hM t ξ

end Integral

/-- The time smearing of a bounded operator against an integrable function exists: the vectors are
Bochner integrals, and the operator norm is at most the `L¹` norm of the function times the norm of
the operator. `module: smeared-probe.apply` -/
theorem smearedProbe_apply (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1) (hinj : Function.Injective X)
    (B : H →L[ℂ] H) (f : ℝ → ℂ) (hf : Integrable f) :
    (∀ ξ, Integrable fun t ↦ f t • timeTranslate X t B ξ) ∧
      (∀ ξ, smearedProbe X B f ξ = ∫ t, f t • timeTranslate X t B ξ) ∧
      ‖smearedProbe X B f‖ ≤ (∫ t, ‖f t‖) * ‖B‖ := by
  have hc := continuous_timeTranslate_apply X h0 h1 hinj B
  have hM := norm_timeTranslate_apply_le X h0 h1 hinj B
  have hW := exists_integral_smul hf hc hM
  have happ (ξ : H) : smearedProbe X B f ξ = ∫ t, f t • timeTranslate X t B ξ := by
    rw [smearedProbe, dite_eq_left hW]
    exact hW.choose_spec ξ
  refine ⟨fun ξ ↦ integrable_smul_of_norm_le hf (hc ξ) fun t ↦ hM t ξ, happ,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_⟩
  rw [happ, mul_assoc]
  exact norm_integral_smul_le hf fun t ↦ hM t ξ

/-- The time smearing is Lipschitz in the function, for the `L¹` norm.
`module: smeared-probe.lipschitz` -/
theorem norm_smearedProbe_sub_le (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (B : H →L[ℂ] H) (f f' : ℝ → ℂ) (hf : Integrable f)
    (hf' : Integrable f') :
    ‖smearedProbe X B f - smearedProbe X B f'‖ ≤ (∫ t, ‖f t - f' t‖) * ‖B‖ := by
  obtain ⟨hi, ha, -⟩ := smearedProbe_apply X h0 h1 hinj B f hf
  obtain ⟨hi', ha', -⟩ := smearedProbe_apply X h0 h1 hinj B f' hf'
  obtain ⟨-, hd, hn⟩ := smearedProbe_apply X h0 h1 hinj B (fun t ↦ f t - f' t) (hf.sub hf')
  have : smearedProbe X B f - smearedProbe X B f' = smearedProbe X B fun t ↦ f t - f' t := by
    ext ξ
    rw [sub_apply, ha, ha', hd, ← integral_sub (hi ξ) (hi' ξ)]
    simp only [sub_smul]
  rwa [this]

/-- The adjoint of a time smearing is the smearing of the adjoint against the conjugate function.
`module: smeared-probe.adjoint` -/
theorem adjoint_smearedProbe (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (B : H →L[ℂ] H) (f : ℝ → ℂ) (hf : Integrable f) :
    ContinuousLinearMap.adjoint (smearedProbe X B f) =
      smearedProbe X (ContinuousLinearMap.adjoint B) (fun t ↦ starRingEnd ℂ (f t)) := by
  have hf' : Integrable fun t ↦ starRingEnd ℂ (f t) :=
    (RCLike.conjLIE (K := ℂ)).integrable_comp_iff.mpr hf
  obtain ⟨hi, ha, -⟩ := smearedProbe_apply X h0 h1 hinj B f hf
  obtain ⟨hi', ha', -⟩ :=
    smearedProbe_apply X h0 h1 hinj (ContinuousLinearMap.adjoint B) _ hf'
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun η ξ ↦ ?_).symm
  rw [ha, ha', ← integral_inner (hi ξ), ← inner_conj_symm, ← integral_inner (hi' η),
    ← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [inner_smul_right, map_mul, inner_conj_symm, Complex.conj_conj,
    ← adjoint_timeTranslate X h0 h1 hinj, ContinuousLinearMap.adjoint_inner_left]

/-- Time translates of a time smearing are continuous in norm, with the modulus of continuity of
the function in `L¹`. `module: smeared-probe.continuity` -/
theorem norm_timeTranslate_smearedProbe_sub_le (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (B : H →L[ℂ] H) (f : ℝ → ℂ) (hf : Integrable f) (t : ℝ) :
    ‖timeTranslate X t (smearedProbe X B f) - smearedProbe X B f‖ ≤
      ‖B‖ * ∫ u, ‖f (u - t) - f u‖ := by
  have hft : Integrable fun u ↦ f (u - t) := hf.comp_sub_right t
  obtain ⟨hi, ha, -⟩ := smearedProbe_apply X h0 h1 hinj B f hf
  obtain ⟨-, hat, -⟩ := smearedProbe_apply X h0 h1 hinj B _ hft
  have key : timeTranslate X t (smearedProbe X B f) = smearedProbe X B fun u ↦ f (u - t) := by
    ext ξ
    change stripUnitary X t (smearedProbe X B f (stripUnitary X (-t) ξ)) = _
    rw [ha, hat, ← ContinuousLinearMap.integral_comp_comm _ (hi _),
      ← integral_add_right_eq_self (fun u ↦ f (u - t) • timeTranslate X u B ξ) t]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have hadd := stripUnitary_add X h0 h1 hinj
    simp only [map_smul, add_sub_cancel_right, timeTranslate, neg_add, hadd,
      ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
    rw [← mul_apply_eq_comp (stripUnitary X t), ← hadd, ← mul_apply_eq_comp (stripUnitary X u),
      ← hadd, add_comm t u]
  rw [key, mul_comm]
  exact norm_smearedProbe_sub_le X h0 h1 hinj B _ f hft hf

/-- The strip unitaries act on an eigenvector of `X` with eigenvalue `y > 0` by the phase
`exp (-i t log y)`. `module: smeared-probe.eigenvector` -/
theorem stripUnitary_apply_of_apply_eq_smul (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (y : ℝ) (hy : 0 < y) (ζ : H) (hζ : X ζ = (y : ℂ) • ζ) (t : ℝ) :
    stripUnitary X t ζ = Complex.exp (-(t * Real.log y) * Complex.I) • ζ := by
  have : IsStarNormal X := (IsSelfAdjoint.of_nonneg h0).isStarNormal
  have h := congr($((stripGenerator_isSelfAdjoint X h0 h1 hinj).2.2.2.2.2.2.2.1 t |>.1) ζ)
  rw [ContinuousLinearMap.comp_apply, hζ, map_smul,
    ContinuousLinearMap.cfc_apply_of_apply_eq_smul_of_continuous
      (continuous_stripUnitary_symbol t) X hζ, mul_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hy] at h
  exact smul_right_injective H (Complex.ofReal_ne_zero.mpr hy.ne') h

section Eigenvectors

/-- The eigenvalues of an injective positive contraction lie in `(0, 1]`. -/
private theorem eigenvalue_mem_Ioc {X : H →L[ℂ] H} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) {y : ℝ} {ζ : H} (hζ : X ζ = (y : ℂ) • ζ) (hne : ζ ≠ 0) :
    0 < y ∧ y ≤ 1 := by
  have hmem := spectrum_re_mem_unitInterval_of_nonneg_le_one h0 h1
    (ContinuousLinearMap.mem_spectrum_of_apply_eq_smul hζ hne)
  rw [Complex.ofReal_re] at hmem
  refine ⟨hmem.1.lt_of_ne fun h ↦ hne (hinj ?_), hmem.2⟩
  rw [hζ, ← h, Complex.ofReal_zero, zero_smul, map_zero]

/-- The range of an energy band of finite rank is spanned by eigenvectors. -/
private theorem energyBand_apply_mem_span {X : H →L[ℂ] H} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) {s : ℝ}
    (hfin : FiniteDimensional ℂ (LinearMap.range (energyBand X s).toLinearMap)) (v : H) :
    energyBand X s v ∈
      Submodule.span ℂ {ζ : H | ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ X ζ = (y : ℂ) • ζ} := by
  have hcomm : Commute (energyBand X s) X := (Commute.refl X).cfc_real _
  set V := LinearMap.range (energyBand X s).toLinearMap
  have hV : ∀ x ∈ V, X.toLinearMap x ∈ V := by
    rintro _ ⟨w, rfl⟩
    exact ⟨X w, congr($(hcomm.eq) w)⟩
  have hT : (X.toLinearMap.restrict hV).IsSymmetric :=
    (IsSelfAdjoint.of_nonneg h0).isSymmetric.restrict_invariant hV
  let b := hT.eigenvectorBasis rfl
  have hb (i) : X (b i : H) = (hT.eigenvalues rfl i : ℂ) • (b i : H) :=
    congrArg Subtype.val (hT.apply_eigenvectorBasis rfl i)
  have hsum := congrArg Subtype.val (b.sum_repr ⟨energyBand X s v, v, rfl⟩)
  rw [← show _ = energyBand X s v from hsum, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hne : (b i : H) ≠ 0 := fun h ↦ b.toBasis.ne_zero i (by simpa using h)
  have hmem := eigenvalue_mem_Ioc h0 h1 hinj (hb i) hne
  exact ⟨_, hmem.1, hmem.2, hb i⟩

/-- The eigenvectors of an injective positive contraction of finite extended trace norm span a
dense subspace. `module: smeared-probe.eigenvectors` -/
theorem dense_span_eigenvectors_of_extendedTraceNorm (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (hT : extendedTraceNorm X ≠ ⊤) :
    Dense (Submodule.span ℂ {ζ : H | ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ X ζ = (y : ℂ) • ζ} : Set H) := by
  refine dense_closure.mp (((IsSelfAdjoint.of_nonneg h0).denseRange_of_injective hinj).mono ?_)
  rintro _ ⟨v, rfl⟩
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨s, hs, hreg, hlt⟩ :=
    exists_extendedTraceNorm_tail_lt X h0 h1 hT (ε / (‖v‖ + 1)) (by positivity)
  have hfin := (finite_spectrum_of_extendedTraceNorm X h0 h1 hT s hs.1).2 hreg
  refine ⟨energyBand X s (X v), energyBand_apply_mem_span h0 h1 hinj hfin _, ?_⟩
  have hcomm : Commute (energyBand X s) X := (Commute.refl X).cfc_real _
  have hnorm : ‖X ∘L (1 - energyBand X s)‖ < ε / (‖v‖ + 1) := by
    have := (extendedTraceNorm_isNorm 0 (X ∘L (1 - energyBand X s)) 0).1.trans_lt hlt
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at this
  have hdiff : X v - energyBand X s (X v) = (X ∘L (1 - energyBand X s)) v := by
    rw [show energyBand X s (X v) = X (energyBand X s v) from congr($(hcomm.eq) v)]
    simp
  rw [dist_eq_norm, hdiff]
  refine ((X ∘L (1 - energyBand X s)).le_of_opNorm_le hnorm.le v).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

end Eigenvectors

section Symbol

private theorem norm_mul_exp_neg_mul_I (z : ℂ) (t w : ℝ) :
    ‖z * Complex.exp (-(t * w) * Complex.I)‖ = ‖z‖ := by
  have := Complex.norm_exp_ofReal_mul_I (-(t * w))
  push_cast at this
  rw [norm_mul, this, mul_one]

private theorem continuous_fourier {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous fun w : ℝ ↦ ∫ t, f t * Complex.exp (-(t * w) * Complex.I) := by
  refine continuous_of_dominated (bound := fun t ↦ ‖f t‖) (fun w ↦ ?_)
    (fun w ↦ .of_forall fun t ↦ (norm_mul_exp_neg_mul_I _ t w).le) hf.norm
    (.of_forall fun t ↦ by fun_prop)
  exact hf.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable

private theorem tendsto_fourier_atBot (f : ℝ → ℂ) :
    Tendsto (fun w : ℝ ↦ ∫ t, f t * Complex.exp (-(t * w) * Complex.I)) atBot (𝓝 0) := by
  have hdiv : Tendsto (fun w : ℝ ↦ w / (2 * Real.pi)) atBot (cocompact ℝ) :=
    (tendsto_id.atBot_div_const (by positivity)).mono_right atBot_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact f).comp hdiv).congr fun w ↦ ?_
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The multiplier of a time smearing at energy `E` is a continuous function on `[0, 1]`: the
Fourier transform of an integrable function at `E + log y`, with the value `0` at `y = 0`.
`module: smeared-probe.symbol` -/
theorem exists_smearing_symbol (f : ℝ → ℂ) (hf : Integrable f) (E : ℝ) :
    ∃ g : C(Set.Icc (0 : ℝ) 1, ℂ), g ⟨0, by simp⟩ = 0 ∧
      ∀ y : Set.Icc (0 : ℝ) 1, 0 < (y : ℝ) →
        g y = ∫ t, f t * Complex.exp (-(t * (E + Real.log y)) * Complex.I) := by
  let φ : ℝ → ℂ := fun w ↦ ∫ t, f t * Complex.exp (-(t * w) * Complex.I)
  have hφ : Continuous φ := continuous_fourier hf
  let G : ℝ → ℂ := fun y ↦ if 0 < y then φ (E + Real.log y) else 0
  have hpos {y : ℝ} (hy : 0 < y) : G y = φ (E + Real.log y) := ite_eq_left hy
  have hneg {y : ℝ} (hy : y ≤ 0) : G y = 0 := ite_eq_right hy.not_gt
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact continuousAt_const.congr <| (eventually_lt_nhds hy).mono fun z hz ↦ (hneg hz.le).symm
    · rw [continuousAt_iff_continuous_left'_right', ContinuousWithinAt, ContinuousWithinAt,
        hneg le_rfl]
      refine ⟨tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun z hz ↦
        (hneg (Set.mem_Iio.mp hz).le).symm, ?_⟩
      exact ((tendsto_fourier_atBot f).comp
        (tendsto_atBot_add_const_left _ E Real.tendsto_log_nhdsGT_zero)).congr' <|
        eventually_mem_nhdsWithin.mono fun z hz ↦ (hpos hz).symm
    · exact (hφ.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hy.ne'))).congr <|
        (eventually_gt_nhds hy).mono fun z hz ↦ (hpos hz).symm
  refine ⟨⟨fun y ↦ G y, hG.comp continuous_subtype_val⟩, hneg le_rfl, fun y hy ↦ ?_⟩
  change G y = _
  rw [hpos hy]
  simp only [φ, Complex.ofReal_add]

end Symbol

/-- On an injective positive contraction `X` of finite extended trace norm, the integral of the
strip unitaries against `f t * exp (-i t E)` is the multiplier of `f` at energy `E`, as a continuous
function of `X`. Hence a time smearing acts on an eigenvector `ξ` of energy `E` as this function of
`X` applied to `B ξ`. `module: smeared-probe.multiplier` -/
theorem smearedProbe_apply_eigenvector (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (hT : extendedTraceNorm X ≠ ⊤) (f : ℝ → ℂ) (hf : Integrable f)
    (E : ℝ) (g : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hg : ∀ y : Set.Icc (0 : ℝ) 1, 0 < (y : ℝ) →
      g y = ∫ t, f t * Complex.exp (-(t * (E + Real.log y)) * Complex.I)) :
    (∀ ζ, Integrable (fun t ↦ (f t * Complex.exp (-(t * E) * Complex.I)) • stripUnitary X t ζ) ∧
        ∫ t, (f t * Complex.exp (-(t * E) * Complex.I)) • stripUnitary X t ζ =
          cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one g z.re) X ζ) ∧
      ∀ (B : H →L[ℂ] H) (ξ : H), X ξ = (Real.exp (-E) : ℂ) • ξ →
        smearedProbe X B f ξ = cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one g z.re) X (B ξ) := by
  have : IsStarNormal X := (IsSelfAdjoint.of_nonneg h0).isStarNormal
  have hfE : Integrable fun t : ℝ ↦ f t * Complex.exp (-(t * E) * Complex.I) :=
    hf.mono (hf.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun t ↦ (norm_mul_exp_neg_mul_I _ t E).le)
  have hU := continuous_stripUnitary_apply X h0 h1 hinj
  have hn (t : ℝ) (ζ : H) : ‖stripUnitary X t ζ‖ ≤ 1 * ‖ζ‖ := by
    rw [one_mul, norm_stripUnitary_apply X h0 h1 hinj]
  have hgc : Continuous fun z : ℂ ↦ Set.IccExtend zero_le_one g z.re :=
    g.continuous.Icc_extend'.comp Complex.continuous_re
  obtain ⟨L, hL⟩ := exists_integral_smul hfE hU hn
  have hLg : L = cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one g z.re) X := by
    refine ContinuousLinearMap.ext_on
      (dense_span_eigenvectors_of_extendedTraceNorm X h0 h1 hinj hT) ?_
    rintro ζ ⟨y, hy, hy1, hζ⟩
    rw [hL, ContinuousLinearMap.cfc_apply_of_apply_eq_smul_of_continuous hgc X hζ,
      Complex.ofReal_re, Set.IccExtend_of_mem _ _ ⟨hy.le, hy1⟩, hg ⟨y, hy.le, hy1⟩ hy,
      ← integral_smul_const]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only
    rw [stripUnitary_apply_of_apply_eq_smul X h0 h1 hinj y hy ζ hζ, smul_smul, mul_assoc,
      ← Complex.exp_add]
    congr 3
    ring
  have hfirst (ζ : H) : ∫ t, (f t * Complex.exp (-(t * E) * Complex.I)) • stripUnitary X t ζ =
      cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one g z.re) X ζ := by rw [← hL, hLg]
  refine ⟨fun ζ ↦ ⟨integrable_smul_of_norm_le hfE (hU ζ) fun t ↦ hn t ζ, hfirst ζ⟩,
    fun B ξ hξ ↦ ?_⟩
  rw [(smearedProbe_apply X h0 h1 hinj B f hf).2.1, ← hfirst]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  change f t • stripUnitary X t (B (stripUnitary X (-t) ξ)) = _
  rw [stripUnitary_apply_of_apply_eq_smul X h0 h1 hinj _ (Real.exp_pos _) ξ hξ, map_smul, map_smul,
    smul_smul, Real.log_exp]
  push_cast
  rw [neg_mul_neg]

end CftAnyons
