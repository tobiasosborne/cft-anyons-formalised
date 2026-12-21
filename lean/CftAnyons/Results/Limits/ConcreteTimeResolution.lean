/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.ForMathlib.ContinuousLinearMapBounds
public import CftAnyons.Results.Carrier.ExpPerturbation
public import CftAnyons.ForMathlib.FourierDilation
public import CftAnyons.ForMathlib.HeatTrace
public import CftAnyons.ForMathlib.SpectralMultiplierBounds
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # Time and heat limits from a reducing band and a growing gap -/

@[expose] public section

open Filter MeasureTheory NormedSpace ContinuousLinearMap Module
open scoped InnerProduct InnerProductSpace Topology

namespace CftAnyons

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local instance completeSpaceOfFiniteDimensionalResolution {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] : CompleteSpace V :=
  FiniteDimensional.completeSpace ℂ V

variable {K : ℕ → Type u} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  [∀ k, FiniteDimensional ℂ (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  [CompleteSpace 𝓗]

private theorem HeatLimit.tendsto_band_cfc
    (P : HeatLimit atTop K G 𝓗) (H : ∀ k, K k →L[ℂ] K k) (hH : ∀ k, IsSelfAdjoint (H k))
    (hXH : ∀ k, P.heat k = exp (-(H k)))
    (Pk : ℕ → 𝓗 →L[ℂ] 𝓗) (hPk : ∀ k, IsStarProjection (Pk k))
    (hPX : ∀ k, Commute (Pk k) P.limitHeat) (D : ℕ → 𝓗 →L[ℂ] 𝓗)
    (hD : ∀ k, IsSelfAdjoint (D k)) (hDP : ∀ k, D k ∘L Pk k = D k)
    (hXD : ∀ k, P.limitHeat ∘L Pk k = exp (-(D k)) ∘L Pk k)
    (B : ∀ k, 𝓗 →L[ℂ] K k) (hB : ∀ k, (B k)† ∘L B k = Pk k)
    (hPlim : ∀ ξ, Tendsto (fun k ↦ Pk k ξ) atTop (𝓝 ξ))
    (hBJ : Tendsto (fun k ↦ ‖(P.emb k).toContinuousLinearMap ∘L B k -
      P.limitEmb.toContinuousLinearMap ∘L Pk k‖) atTop (𝓝 0))
    (hred : ∀ k, Commute (H k) (B k ∘L (B k)†))
    (n g : ℕ → ℝ) (hn : ∀ k, 0 < n k) (hninf : Tendsto n atTop atTop)
    (hBH : Tendsto (fun k ↦ ‖(B k)† ∘L H k ∘L B k - D k‖ / n k) atTop (𝓝 0))
    (hgap : ∀ k, g k • (1 - B k ∘L (B k)†) ≤
      (1 - B k ∘L (B k)†) ∘L H k ∘L (1 - B k ∘L (B k)†))
    (hg : Tendsto (fun k ↦ g k / n k) atTop atTop)
    (F : ℝ → ℂ) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ x ≥ 0, ‖F x‖ ≤ M)
    (hFc : ContinuousAt F 0) (hF₀ : F 0 = 1) (hFinfty : Tendsto F atTop (𝓝 0)) (ζ : G) :
    Tendsto (fun k ↦ P.emb k (cfc (fun z : ℂ ↦ F z.re) ((n k)⁻¹ • H k)
      (((P.emb k).toContinuousLinearMap†) ζ))) atTop
      (𝓝 (P.limitEmb ((P.limitEmb.toContinuousLinearMap†) ζ))) := by
  let j (k : ℕ) := (P.emb k).toContinuousLinearMap
  let J := P.limitEmb.toContinuousLinearMap
  let X := P.limitHeat
  let A (k : ℕ) := (n k)⁻¹ • H k
  let T (k : ℕ) := cfc (fun z : ℂ ↦ F z.re) (A k)
  let Q (k : ℕ) := B k ∘L (B k)†
  let U (k : ℕ) := j k ∘L B k
  let C₀ (k : ℕ) := (B k)† ∘L H k ∘L B k
  have hBspec (k) := partial_isometry_support (hPk k) (hB k)
  have hBn (k) := (hBspec k).2.2
  have hQ' (k) : IsStarProjection (1 - Q k) := (hBspec k).2.1.one_sub
  have hH₀ (k) : 0 ≤ H k := by
    have h := spectrum_nonpos_of_exp_neg_le_one (hH k) (hXH k ▸ P.heat_le_one k)
    have hp : 0 ≤ cfc (fun t : ℝ ↦ -t) (-(H k)) :=
      cfc_nonneg (fun t ht ↦ neg_nonneg.mpr (h t ht))
    rwa [cfc_neg_id (R := ℝ) (-(H k)) (hH k).neg, neg_neg] at hp
  have hA (k) : 0 ≤ A k := smul_nonneg (inv_nonneg.mpr (hn k).le) (hH₀ k)
  have hT (k) : ‖T k‖ ≤ M := by
    refine norm_cfc_le hM fun z hz ↦ hF z.re ?_
    have hr := (IsSelfAdjoint.spectrumRestricts (hA k).isSelfAdjoint).apply_mem hz
    exact spectrum_nonneg_of_nonneg (hA k) hr
  have hQB (k) : Q k ∘L B k = B k := by
    change (B k ∘L (B k)†) ∘L B k = B k
    rw [comp_assoc, hB, (hBspec k).1]
  have hHB (k) : H k ∘L B k = B k ∘L C₀ k := by
    calc
      H k ∘L B k = H k ∘L (Q k ∘L B k) := by rw [hQB]
      _ = Q k ∘L (H k ∘L B k) := by
        rw [← comp_assoc, show H k ∘L Q k = Q k ∘L H k from (hred k).eq, comp_assoc]
      _ = B k ∘L C₀ k := comp_assoc _ _ _
  have hDX (k) : ‖D k ∘L X‖ ≤ 1 :=
    norm_generator_comp_heat_le P.limitHeat_le_one (hD k) (hPk k) (hPX k) (hDP k) (hXD k)
  have hAX (x : 𝓗) : Tendsto (fun k ↦ ‖A k (B k (X x))‖) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ (n k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hninf
    refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_
      (show Tendsto (fun k ↦ ‖C₀ k - D k‖ / n k * ‖X x‖ + (n k)⁻¹ * ‖x‖) atTop (𝓝 0) by
        simpa only [zero_mul, add_zero] using
          (hBH.mul_const ‖X x‖).add (hinv.mul_const ‖x‖))
    intro k
    have h := DFunLike.congr_fun (hHB k) (X x)
    change H k (B k (X x)) = B k (C₀ k (X x)) at h
    have hd := (D k ∘L X).le_of_opNorm_le (hDX k) x
    have hb : ‖B k (C₀ k (X x))‖ ≤ ‖C₀ k (X x)‖ := by
      simpa only [one_mul] using (B k).le_of_opNorm_le (hBn k) (C₀ k (X x))
    have hc := (C₀ k - D k).le_opNorm (X x)
    have hsum : ‖C₀ k (X x)‖ ≤ ‖C₀ k - D k‖ * ‖X x‖ + ‖x‖ := by
      calc
        ‖C₀ k (X x)‖ = ‖(C₀ k - D k) (X x) + D k (X x)‖ := by rw [sub_apply, sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans
          (add_le_add hc (by simpa only [comp_apply, one_mul] using hd))
    rw [show A k (B k (X x)) = (n k)⁻¹ • H k (B k (X x)) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hn k).le), h]
    calc
      _ ≤ (n k)⁻¹ * (‖C₀ k - D k‖ * ‖X x‖ + ‖x‖) :=
        mul_le_mul_of_nonneg_left (hb.trans hsum) (inv_nonneg.mpr (hn k).le)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hsmall (x : 𝓗) : Tendsto (fun k ↦ j k ((T k - 1) (B k x))) atTop (𝓝 0) := by
    have hXrange : DenseRange X :=
      P.limitHeat_nonneg.isSelfAdjoint.denseRange_of_injective P.limitHeat_injective
    refine hXrange.tendsto_nhds_const_of_eventually_dist_le
      (f := fun k (x : 𝓗) ↦ j k ((T k - 1) (B k x))) (l := atTop) (K := M + 1) (by positivity)
      (.of_forall fun k x y ↦ ?_) ?_ x
    · rw [dist_eq_norm, ← map_sub, ← map_sub, ← map_sub, dist_eq_norm]
      change ‖P.emb k ((T k - 1) (B k (x - y)))‖ ≤ _
      rw [(P.emb k).norm_map]
      refine ((T k - 1).le_of_opNorm_le ((norm_sub_le _ _).trans
        (add_le_add (hT k) ContinuousLinearMap.norm_id_le)) _).trans ?_
      gcongr
      simpa only [one_mul] using (B k).le_of_opNorm_le (hBn k) (x - y)
    · rintro _ ⟨y, rfl⟩
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      obtain ⟨L, -, hbound⟩ := norm_cfc_sub_one_apply_le F hM hF hFc hF₀
        (ε := ε / (2 * (‖X y‖ + 1))) (by positivity)
      have hh := Metric.tendsto_nhds.1 ((hAX y).const_mul L) (ε / 2) (half_pos hε)
      filter_upwards [hh] with k hk
      rw [dist_zero_right]
      change ‖P.emb k ((T k - 1) (B k (X y)))‖ < ε
      rw [(P.emb k).norm_map, sub_apply, one_apply_eq_self]
      have hk' : L * ‖A k (B k (X y))‖ < ε / 2 :=
        (le_abs_self _).trans_lt (by simpa [Real.dist_0_eq_abs] using hk)
      have hab := hbound (hA k) (B k (X y))
      have hnx : ‖B k (X y)‖ ≤ ‖X y‖ := by
        simpa only [one_mul] using (B k).le_of_opNorm_le (hBn k) (X y)
      have hcoef : ε / (2 * (‖X y‖ + 1)) * ‖B k (X y)‖ ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      exact hab.trans_lt (by linarith)
  have hhigh : Tendsto (fun k ↦ ‖T k ∘L (1 - Q k)‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hev := Metric.tendsto_nhds.1 hFinfty (ε / 2) (half_pos hε)
    obtain ⟨a, ha⟩ := eventually_atTop.1 hev
    filter_upwards [(tendsto_atTop.1 hg) a] with k hk
    have hgap' : (g k / n k) • (1 - Q k) ≤ (1 - Q k) ∘L A k ∘L (1 - Q k) := by
      change _ ≤ (1 - Q k) ∘L ((n k)⁻¹ • H k) ∘L (1 - Q k)
      rw [smul_comp, comp_smul, div_eq_inv_mul, ← smul_smul]
      exact smul_le_smul_of_nonneg_left (hgap k) (inv_nonneg.mpr (hn k).le)
    have hcomm : Commute (A k) (1 - Q k) :=
      (Commute.sub_right (Commute.one_right _) (hred k)).smul_left _
    have hb := norm_cfc_comp_complement_le (hA k).isSelfAdjoint (hQ' k) hcomm (half_pos hε).le
      hgap' F (fun y hy ↦ by simpa only [dist_zero_right] using (ha y (hk.trans hy)).le)
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hb.trans_lt (half_lt_self hε)
  have hcompare (x : 𝓗) : Tendsto (fun k ↦ U k x) atTop (𝓝 (J x)) := by
    refine (J.continuous.continuousAt.tendsto.comp (hPlim x)).congr_dist
      (squeeze_zero (fun _ ↦ dist_nonneg) ?_ (by simpa using hBJ.mul_const ‖x‖))
    intro k
    rw [dist_comm, dist_eq_norm]
    exact (U k - J ∘L Pk k).le_opNorm x
  have hadj : Tendsto (fun k ↦ ((U k)†) ζ) atTop (𝓝 ((J†) ζ)) := by
    refine ((hPlim ((J†) ζ))).congr_dist
      (squeeze_zero (fun _ ↦ dist_nonneg) ?_ (by simpa using hBJ.mul_const ‖ζ‖))
    intro k
    have h := (((U k - J ∘L Pk k)†)).le_opNorm ζ
    rw [LinearIsometryEquiv.norm_map, map_sub, sub_apply, adjoint_comp J,
      (hPk k).isSelfAdjoint.adjoint_eq, comp_apply] at h
    rwa [dist_comm, dist_eq_norm]
  have hband (x : 𝓗) : Tendsto (fun k ↦ j k (T k (B k x))) atTop (𝓝 (J x)) := by
    simpa only [sub_apply, one_apply_eq_self, map_sub, U, comp_apply, sub_add_cancel, zero_add]
      using (hsmall x).add (hcompare x)
  change Tendsto (fun k ↦ j k (T k (((j k)†) ζ))) atTop (𝓝 (J ((J†) ζ)))
  refine (hband ((J†) ζ)).congr_dist (squeeze_zero
    (g := fun k ↦ M * ‖((U k)†) ζ - (J†) ζ‖ + ‖T k ∘L (1 - Q k)‖ * ‖ζ‖)
    (fun _ ↦ dist_nonneg) ?_ ?_)
  · intro k
    have heq : j k (T k (((j k)†) ζ)) - j k (T k (B k ((J†) ζ))) =
        j k (T k (B k (((U k)†) ζ - (J†) ζ))) +
          j k ((T k ∘L (1 - Q k)) (((j k)†) ζ)) := by
      simp only [U, Q, adjoint_comp, comp_apply, one_apply_eq_self, sub_apply, map_sub]
      abel
    rw [dist_comm, dist_eq_norm, heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · change ‖P.emb k (T k (B k _))‖ ≤ M * ‖((U k)†) ζ - (J†) ζ‖
      rw [(P.emb k).norm_map]
      refine ((T k).le_of_opNorm_le (hT k) _).trans ?_
      gcongr
      simpa only [one_mul] using (B k).le_of_opNorm_le (hBn k) (((U k)†) ζ - (J†) ζ)
    · change ‖P.emb k _‖ ≤ ‖T k ∘L (1 - Q k)‖ * ‖ζ‖
      rw [(P.emb k).norm_map]
      refine ((T k ∘L (1 - Q k)).le_opNorm _).trans ?_
      gcongr
      have hnorm : ‖(j k)†‖ ≤ 1 := by
        simpa only [LinearIsometryEquiv.norm_map] using (P.emb k).norm_toContinuousLinearMap_le
      simpa only [one_mul] using ((j k)†).le_of_opNorm_le hnorm ζ
  · simpa only [mul_zero, zero_mul, add_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.1 hadj).const_mul M).add (hhigh.mul_const ‖ζ‖)

private theorem exp_neg_apply_eigenvector (H : E →L[ℂ] E) {e : ℝ} {x : E}
    (hx : H x = (e : ℂ) • x) : exp (-H) x = (Real.exp (-e) : ℂ) • x := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul] using
    exp_neg_smul_apply_of_apply_eq_smul H 1 x e hx

private theorem stripUnitary_exp_neg (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (hX : 0 ≤ exp (-H)) (t : ℝ) :
    stripUnitary (exp (-H)) t = exp (((t : ℂ) * Complex.I) • H) := by
  let b := hH.isSymmetric.eigenvectorBasis (n := finrank ℂ E) rfl
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  let e := hH.isSymmetric.eigenvalues rfl i
  have hb : H (b i) = (e : ℂ) • b i := hH.isSymmetric.apply_eigenvectorBasis rfl i
  have hXb := exp_neg_apply_eigenvector H hb
  have hu := DFunLike.congr_fun (stripUnitary_comp (exp (-H)) t (exists_stripUnitary _ _)) (b i)
  change stripUnitary (exp (-H)) t (exp (-H) (b i)) = _ at hu
  rw [hXb, map_smul, cfc_apply_of_apply_eq_smul _ _ hXb hX.isSelfAdjoint.isStarNormal, mul_smul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp] at hu
  change stripUnitary (exp (-H)) t (b i) = exp (((t : ℂ) * Complex.I) • H) (b i)
  rw [exp_apply_of_apply_eq_smul _ _ (((t : ℂ) * Complex.I) * e)
    (by rw [smul_apply, hb, smul_smul]), ← Complex.exp_eq_exp_ℂ]
  apply smul_right_injective E (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-e)))
  have hphase' : -((t : ℂ) * ((-e : ℝ) : ℂ)) * Complex.I = (t : ℂ) * Complex.I * e := by
    push_cast
    ring
  simpa only [hphase'] using hu

private theorem integral_stripUnitary_eq_cfc (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (hX : 0 ≤ exp (-H)) {f : ℝ → ℂ} (hf : Integrable f) {a : ℝ} (ha : 0 < a) (x : E) :
    (∫ t, ((a : ℂ)⁻¹ * f (t / a)) • stripUnitary (exp (-H)) t x) =
      cfc (fun z : ℂ ↦ ∫ u, f u * Complex.exp (-((u : ℂ) * ((-z.re : ℝ) : ℂ)) * Complex.I))
        (a • H) x := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let g (t : ℝ) := ((a : ℂ)⁻¹ * f (t / a)) • exp (((t : ℂ) * Complex.I) • H)
  have hg : Integrable g := by
    refine ((hf.comp_div ha.ne').const_mul _).smul_bdd 1 ?_ (.of_forall fun t ↦ ?_)
    · exact (NormedSpace.exp_continuous.comp (by fun_prop : Continuous fun t : ℝ ↦
        ((t : ℂ) * Complex.I) • H)).aestronglyMeasurable
    · simpa only [Complex.ofReal_neg, neg_neg] using norm_exp_neg_I_smul_le_one H hH (-t)
  simp_rw [stripUnitary_exp_neg H hH hX]
  change (∫ t, g t x) = _
  rw [← ContinuousLinearMap.integral_apply hg x]
  change (∫ t, g t) x = _
  suffices heq : (∫ t, g t) =
      cfc (fun z : ℂ ↦ ∫ u, f u * Complex.exp (-((u : ℂ) * ((-z.re : ℝ) : ℂ)) * Complex.I))
        (a • H) by rw [heq]
  let b := hH.isSymmetric.eigenvectorBasis (n := finrank ℂ E) rfl
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  let e := hH.isSymmetric.eigenvalues rfl i
  have hb : H (b i) = (e : ℂ) • b i := hH.isSymmetric.apply_eigenvectorBasis rfl i
  have hs : (a • H) (b i) = ((a * e : ℝ) : ℂ) • b i := by
    rw [smul_apply, hb, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, Complex.ofReal_mul]
    rfl
  change (∫ t, g t) (b i) =
    cfc (fun z : ℂ ↦ ∫ u, f u * Complex.exp (-((u : ℂ) * ((-z.re : ℝ) : ℂ)) * Complex.I))
      (a • H) (b i)
  rw [cfc_re_apply_eigenvector (isSelfAdjoint_real_smul a hH)
    (fun z : ℝ ↦ ∫ u, f u * Complex.exp (-((u : ℂ) * ((-z : ℝ) : ℂ)) * Complex.I)) hs]
  rw [ContinuousLinearMap.integral_apply hg (b i)]
  change (∫ t, g t (b i)) = _
  have hval (t : ℝ) : g t (b i) =
      ((a : ℂ)⁻¹ * f (t / a) * Complex.exp (-((t : ℂ) * ((-e : ℝ) : ℂ)) * Complex.I)) • b i := by
    dsimp only [g]
    rw [smul_apply, exp_apply_of_apply_eq_smul _ _ (((t : ℂ) * Complex.I) * e)
      (by rw [smul_apply, hb, smul_smul]), ← Complex.exp_eq_exp_ℂ, smul_smul]
    have hp : (t : ℂ) * Complex.I * e = -((t : ℂ) * ((-e : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [hp]
  simp_rw [hval]
  rw [integral_smul_const, integral_inv_mul_comp_div_mul_exp f ha (-e)]
  simp only [mul_neg, Complex.ofReal_neg, Complex.ofReal_mul]

private theorem rpow_exp_neg_eq_cfc (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (hX : 0 ≤ exp (-H)) (a : ℝ) :
    exp (-H) ^ a = cfc (fun z : ℂ ↦ (Real.exp (-z.re) : ℂ)) (a • H) := by
  let b := hH.isSymmetric.eigenvectorBasis (n := finrank ℂ E) rfl
  rw [CFC.rpow_eq_cfc_real (ha := hX), cfc_real_eq_complex _ hX.isSelfAdjoint]
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  let e := hH.isSymmetric.eigenvalues rfl i
  have hb : H (b i) = (e : ℂ) • b i := hH.isSymmetric.apply_eigenvectorBasis rfl i
  have hs : (a • H) (b i) = ((a * e : ℝ) : ℂ) • b i := by
    rw [smul_apply, hb, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, Complex.ofReal_mul]
    rfl
  change cfc (fun z : ℂ ↦ ((z.re ^ a : ℝ) : ℂ)) (exp (-H)) (b i) =
    cfc (fun z : ℂ ↦ (Real.exp (-z.re) : ℂ)) (a • H) (b i)
  rw [cfc_re_apply_eigenvector hX.isSelfAdjoint (fun x : ℝ ↦ ((x ^ a : ℝ) : ℂ))
    (exp_neg_apply_eigenvector H hb),
    cfc_re_apply_eigenvector (isSelfAdjoint_real_smul a hH) (fun x ↦ (Real.exp (-x) : ℂ)) hs]
  simp only [← Real.exp_mul, neg_mul, mul_comm e a]

/-- A growing gap and a controlled reducing band give the concrete time resolution.
`module: concrete-time-resolution.resolution` -/
theorem HeatLimit.tendsto_band_time_resolution
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    (P : HeatLimit atTop K G 𝓗) (H : ∀ k, K k →L[ℂ] K k) (hH : ∀ k, IsSelfAdjoint (H k))
    (hXH : ∀ k, P.heat k = exp (-(H k)))
    (Pk : ℕ → 𝓗 →L[ℂ] 𝓗) (hPk : ∀ k, IsStarProjection (Pk k))
    (hPX : ∀ k, Commute (Pk k) P.limitHeat) (D : ℕ → 𝓗 →L[ℂ] 𝓗)
    (hD : ∀ k, IsSelfAdjoint (D k)) (hDP : ∀ k, D k ∘L Pk k = D k)
    (hXD : ∀ k, P.limitHeat ∘L Pk k = exp (-(D k)) ∘L Pk k)
    (B : ∀ k, 𝓗 →L[ℂ] K k) (hB : ∀ k, (B k)† ∘L B k = Pk k)
    (hPlim : ∀ ξ, Tendsto (fun k ↦ Pk k ξ) atTop (𝓝 ξ))
    (hBJ : Tendsto (fun k ↦ ‖(P.emb k).toContinuousLinearMap ∘L B k -
      P.limitEmb.toContinuousLinearMap ∘L Pk k‖) atTop (𝓝 0))
    (hred : ∀ k, Commute (H k) (B k ∘L (B k)†))
    (n g : ℕ → ℝ) (hn : ∀ k, 0 < n k) (hninf : Tendsto n atTop atTop)
    (hBH : Tendsto (fun k ↦ ‖(B k)† ∘L H k ∘L B k - D k‖ / n k) atTop (𝓝 0))
    (hgap : ∀ k, g k • (1 - B k ∘L (B k)†) ≤
      (1 - B k ∘L (B k)†) ∘L H k ∘L (1 - B k ∘L (B k)†))
    (hg : Tendsto (fun k ↦ g k / n k) atTop atTop)
    (f : ℝ → ℂ) (hf : MeasureTheory.Integrable f) (hf1 : ∫ u, f u = 1) (ζ : G) :
    Tendsto (fun k ↦ P.emb k (∫ t, ((((n k)⁻¹ : ℝ) : ℂ)⁻¹ * f (t / (n k)⁻¹)) •
      stripUnitary (P.heat k) t (((P.emb k).toContinuousLinearMap†) ζ))) atTop
      (𝓝 (P.limitEmb ((P.limitEmb.toContinuousLinearMap†) ζ))) := by
  let F (w : ℝ) := ∫ u, f u * Complex.exp (-((u : ℂ) * ((-w : ℝ) : ℂ)) * Complex.I)
  have hFc : Continuous F := by
    simpa only [F, Function.comp_def] using hf.continuous_integral_mul_exp.comp continuous_neg
  have hF₀ : F 0 = 1 := by simpa [F] using hf1
  have hFinfty : Tendsto F atTop (𝓝 0) := by
    simpa only [F, Function.comp_def] using
      ((tendsto_integral_mul_exp_cocompact f).mono_left atBot_le_cocompact).comp
        tendsto_neg_atTop_atBot
  refine (P.tendsto_band_cfc H hH hXH Pk hPk hPX D hD hDP hXD B hB hPlim hBJ hred
    n g hn hninf hBH hgap hg F (M := ∫ u, ‖f u‖)
    (integral_nonneg fun _ ↦ norm_nonneg _) (fun w _ ↦ norm_integral_mul_exp_le f (-w))
    hFc.continuousAt hF₀ hFinfty ζ).congr fun k ↦ ?_
  congr 1
  have h := integral_stripUnitary_eq_cfc (H k) (hH k) ((hXH k) ▸ P.heat_nonneg k)
    hf (inv_pos.mpr (hn k)) (((P.emb k).toContinuousLinearMap†) ζ)
  rw [hXH k]
  exact h.symm

/-- A growing gap and a controlled reducing band give the concrete short heat limit.
`module: concrete-time-resolution.heat` -/
theorem HeatLimit.tendsto_band_heat
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    (P : HeatLimit atTop K G 𝓗) (H : ∀ k, K k →L[ℂ] K k) (hH : ∀ k, IsSelfAdjoint (H k))
    (hXH : ∀ k, P.heat k = exp (-(H k)))
    (Pk : ℕ → 𝓗 →L[ℂ] 𝓗) (hPk : ∀ k, IsStarProjection (Pk k))
    (hPX : ∀ k, Commute (Pk k) P.limitHeat) (D : ℕ → 𝓗 →L[ℂ] 𝓗)
    (hD : ∀ k, IsSelfAdjoint (D k)) (hDP : ∀ k, D k ∘L Pk k = D k)
    (hXD : ∀ k, P.limitHeat ∘L Pk k = exp (-(D k)) ∘L Pk k)
    (B : ∀ k, 𝓗 →L[ℂ] K k) (hB : ∀ k, (B k)† ∘L B k = Pk k)
    (hPlim : ∀ ξ, Tendsto (fun k ↦ Pk k ξ) atTop (𝓝 ξ))
    (hBJ : Tendsto (fun k ↦ ‖(P.emb k).toContinuousLinearMap ∘L B k -
      P.limitEmb.toContinuousLinearMap ∘L Pk k‖) atTop (𝓝 0))
    (hred : ∀ k, Commute (H k) (B k ∘L (B k)†))
    (n g : ℕ → ℝ) (hn : ∀ k, 0 < n k) (hninf : Tendsto n atTop atTop)
    (hBH : Tendsto (fun k ↦ ‖(B k)† ∘L H k ∘L B k - D k‖ / n k) atTop (𝓝 0))
    (hgap : ∀ k, g k • (1 - B k ∘L (B k)†) ≤
      (1 - B k ∘L (B k)†) ∘L H k ∘L (1 - B k ∘L (B k)†))
    (hg : Tendsto (fun k ↦ g k / n k) atTop atTop)
    (ζ : G) : Tendsto (fun k ↦ P.emb k ((P.heat k ^ (n k)⁻¹)
      (((P.emb k).toContinuousLinearMap†) ζ))) atTop
      (𝓝 (P.limitEmb ((P.limitEmb.toContinuousLinearMap†) ζ))) := by
  let F (w : ℝ) : ℂ := Real.exp (-w)
  have hFc : Continuous F := by fun_prop
  have hFinfty : Tendsto F atTop (𝓝 0) := by
    simpa only [F, Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  refine (P.tendsto_band_cfc H hH hXH Pk hPk hPX D hD hDP hXD B hB hPlim hBJ hred
    n g hn hninf hBH hgap hg F zero_le_one (fun w hw ↦ by
      simpa only [F, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)) hFc.continuousAt (by simp [F]) hFinfty ζ).congr
      fun k ↦ ?_
  rw [hXH, rpow_exp_neg_eq_cfc (H k) (hH k) ((hXH k) ▸ P.heat_nonneg k)]

end CftAnyons
