/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StripUnitary
public import CftAnyons.ForMathlib.CfcIsometryComp
public import CftAnyons.ForMathlib.ContinuousLinearMapBounds
public import CftAnyons.Results.Limits.HeatFunctions.Cfc
public import CftAnyons.Results.Limits.StripGeneratorCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Strip unitaries in a heat limit

The strip unitary at time `t` comes from the function `x ↦ x e^{-it log x}` on
`[0, 1]`, which is Lipschitz in `t`. Its convergence in a heat limit, locally
uniformly in `t`, follows from the uniform convergence of functions of the
heats on the range of the limit heat, whose range is dense.
-/

@[expose] public section

open Filter Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- The function `x ↦ x e^{-it log x}` on `[0, 1]`, as a continuous map. -/
private noncomputable def stripSymbol (t : ℝ) : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun x ↦ ((x : ℝ) : ℂ) * Complex.exp (-(t * Real.log ‖((x : ℝ) : ℂ)‖) * Complex.I),
    (continuous_stripUnitary_symbol t).comp
      (Complex.continuous_ofReal.comp continuous_subtype_val)⟩

private theorem stripSymbol_apply (t : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    stripSymbol t x =
      ((x : ℝ) : ℂ) * Complex.exp (-(t * Real.log (x : ℝ)) * Complex.I) := by
  have hx : 0 ≤ (x : ℝ) := x.2.1
  change ((x : ℝ) : ℂ) * Complex.exp (-(t * Real.log ‖((x : ℝ) : ℂ)‖) * Complex.I) = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

private theorem stripSymbol_apply_zero (t : ℝ) : stripSymbol t 0 = 0 := by
  rw [stripSymbol_apply]
  simp

private theorem mul_abs_log_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r * |Real.log r| ≤ 1 := by
  rcases eq_or_lt_of_le hr0 with rfl | hr
  · simp
  have hlog : |Real.log r| = -Real.log r := abs_of_nonpos (Real.log_nonpos hr.le hr1)
  have h1 : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h1
  have h2 : r * (-Real.log r) ≤ r * (r⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hr.le
  rw [hlog]
  refine h2.trans ?_
  rw [mul_sub, mul_inv_cancel₀ hr.ne', mul_one]
  linarith

private theorem norm_stripSymbol_sub_apply_le (s t : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    ‖stripSymbol t x - stripSymbol s x‖ ≤ |t - s| := by
  rw [stripSymbol_apply, stripSymbol_apply]
  set r : ℝ := (x : ℝ) with hrdef
  have hr0 : 0 ≤ r := x.2.1
  have hr1 : r ≤ 1 := x.2.2
  set A : ℂ := -(t * Real.log r) * Complex.I with hA
  set B : ℂ := -(s * Real.log r) * Complex.I with hB
  have h1 : Complex.exp B * (Complex.exp (A - B) - 1) =
      Complex.exp A - Complex.exp B := by
    rw [mul_sub, mul_one, ← Complex.exp_add, show B + (A - B) = A by ring]
  have hfactor : (r : ℂ) * Complex.exp A - (r : ℂ) * Complex.exp B =
      (r : ℂ) * (Complex.exp B * (Complex.exp (A - B) - 1)) := by
    rw [h1, mul_sub]
  rw [hfactor, norm_mul, norm_mul]
  have hBnorm : ‖Complex.exp B‖ = 1 := by
    have hBeq : B = ((-(s * Real.log r) : ℝ) : ℂ) * Complex.I := by
      rw [hB]; push_cast; ring
    rw [hBeq]
    exact Complex.norm_exp_ofReal_mul_I _
  have hAB : A - B = Complex.I * ((-((t - s) * Real.log r) : ℝ) : ℂ) := by
    rw [hA, hB]; push_cast; ring
  have hnorm1 : ‖Complex.exp (A - B) - 1‖ ≤ |t - s| * |Real.log r| := by
    rw [hAB]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -((t - s) * Real.log r))).trans_eq ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul]
  rw [hBnorm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  calc r * ‖Complex.exp (A - B) - 1‖ ≤ r * (|t - s| * |Real.log r|) :=
        mul_le_mul_of_nonneg_left hnorm1 hr0
    _ = |t - s| * (r * |Real.log r|) := by ring
    _ ≤ |t - s| * 1 :=
        mul_le_mul_of_nonneg_left (mul_abs_log_le_one hr0 hr1) (abs_nonneg _)
    _ = |t - s| := mul_one _

private theorem norm_stripSymbol_sub_le (s t : ℝ) :
    ‖stripSymbol t - stripSymbol s‖ ≤ |t - s| := by
  refine (ContinuousMap.norm_le (f := stripSymbol t - stripSymbol s) (abs_nonneg _)).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply]
  exact norm_stripSymbol_sub_apply_le s t x

private theorem continuous_stripSymbol : Continuous stripSymbol := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_stripSymbol_sub_le t s) ?_
  rwa [Real.dist_eq] at hs

private theorem cfc_ext_stripSymbol_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (t : ℝ) :
    cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) X =
      cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X := by
  apply cfc_congr
  intro z hz
  have hmem : z.re ∈ Set.Icc (0 : ℝ) 1 :=
    spectrum_re_mem_unitInterval_of_nonneg_le_one h0 h1 hz
  have hzre : z = (z.re : ℂ) := (IsSelfAdjoint.of_nonneg h0).mem_spectrum_eq_re hz
  have hnorm : ‖z‖ = z.re := by
    conv_lhs => rw [hzre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmem.1]
  change Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re =
    z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)
  rw [Set.IccExtend_of_mem zero_le_one _ hmem, stripSymbol_apply]
  dsimp only
  rw [hnorm, ← hzre]

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- In a heat limit, `j_i U_t^{X_i} j_i† J ξ → J U_t^X ξ` along the filter,
uniformly for `t` in a compact interval. `module: heat-functions.unitary` -/
theorem HeatLimit.tendsto_stripUnitary (P : HeatLimit l K G 𝓗) (T : ℝ) (ξ : 𝓗) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Set.Icc (-T) T,
      ‖P.emb i (stripUnitary (P.heat i) t
            (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb ξ))) -
          P.limitEmb (stripUnitary P.limitHeat t ξ)‖ < ε := by
  set Y : ι → G →L[ℂ] G := fun i ↦ (P.emb i).toContinuousLinearMap ∘L P.heat i ∘L
    ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap with hYdef
  set Y₀ : G →L[ℂ] G := P.limitEmb.toContinuousLinearMap ∘L P.limitHeat ∘L
    ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap with hY₀def
  have hnorm : Tendsto (fun i ↦ ‖Y i - Y₀‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (by
      simpa only [hYdef, hY₀def] using P.tendsto_heat_and_trace.1)
  have hpt : ∀ i (z : K i), ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
      ((P.emb i).toContinuousLinearMap z) = z := by
    intro i z
    have h := DFunLike.congr_fun (LinearIsometry.adjoint_comp_self (P.emb i)) z
    rwa [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
  have hptJ : ∀ z : 𝓗, ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap
      (P.limitEmb.toContinuousLinearMap z) = z := by
    intro z
    have h := DFunLike.congr_fun (LinearIsometry.adjoint_comp_self P.limitEmb) z
    rwa [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
  have hnormemb : ∀ i (z : K i), ‖(P.emb i).toContinuousLinearMap z‖ = ‖z‖ :=
    fun i z ↦ (P.emb i).norm_map z
  have hnormJ : ∀ z : 𝓗, ‖P.limitEmb.toContinuousLinearMap z‖ = ‖z‖ :=
    fun z ↦ P.limitEmb.norm_map z
  have hJX : ∀ η : 𝓗, P.limitEmb.toContinuousLinearMap (P.limitHeat η) =
      Y₀ (P.limitEmb.toContinuousLinearMap η) := by
    intro η
    simp only [hY₀def, ContinuousLinearMap.comp_apply, hptJ]
  have hUi : ∀ i t, stripUnitary (P.heat i) t ∘L P.heat i =
        cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) (P.heat i) ∧
      stripUnitary (P.heat i) t ∈ unitary (K i →L[ℂ] K i) := by
    intro i t
    obtain ⟨_, _, _, _, _, _, _, hU, -⟩ := stripGenerator_isSelfAdjoint (P.heat i)
      (P.heat_nonneg i) (P.heat_le_one i) (P.heat_injective i)
    refine ⟨?_, (hU t).2.2⟩
    rw [cfc_ext_stripSymbol_eq (P.heat i) (P.heat_nonneg i) (P.heat_le_one i) t]
    exact (hU t).1
  have hU₀ : ∀ t, stripUnitary P.limitHeat t ∘L P.limitHeat =
        cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) P.limitHeat ∧
      stripUnitary P.limitHeat t ∈ unitary (𝓗 →L[ℂ] 𝓗) := by
    intro t
    obtain ⟨_, _, _, _, _, _, _, hU, -⟩ := stripGenerator_isSelfAdjoint P.limitHeat
      P.limitHeat_nonneg P.limitHeat_le_one P.limitHeat_injective
    refine ⟨?_, (hU t).2.2⟩
    rw [cfc_ext_stripSymbol_eq P.limitHeat P.limitHeat_nonneg P.limitHeat_le_one t]
    exact (hU t).1
  have hmove : ∀ i (η : 𝓗), ‖ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
        (P.limitEmb.toContinuousLinearMap (P.limitHeat η)) -
      P.heat i (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
        (P.limitEmb.toContinuousLinearMap η))‖ ≤ ‖Y i - Y₀‖ * ‖η‖ := by
    intro i η
    have hYiapply : ∀ w : G, ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
        (Y i w) = P.heat i (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap w) := by
      intro w
      have hw : Y i w = (P.emb i).toContinuousLinearMap (P.heat i
          (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap w)) := by
        simp only [hYdef, ContinuousLinearMap.comp_apply]
      rw [hw, hpt]
    have hid : ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap (P.limitHeat η)) -
        P.heat i (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap η)) =
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          ((Y₀ - Y i) (P.limitEmb.toContinuousLinearMap η)) := by
      rw [sub_apply, map_sub, hJX η, hYiapply]
    rw [hid]
    have hnormsub : ‖Y₀ - Y i‖ = ‖Y i - Y₀‖ := by
      rw [← neg_sub (Y i) Y₀, norm_neg]
    have hnormJ : ‖P.limitEmb.toContinuousLinearMap η‖ = ‖η‖ := P.limitEmb.norm_map η
    refine ((P.emb i).norm_adjoint_toContinuousLinearMap_apply_le _).trans ?_
    have h := (Y₀ - Y i).le_opNorm (P.limitEmb.toContinuousLinearMap η)
    rwa [hnormsub, hnormJ] at h
  have htimes : ∀ i t (η : 𝓗), ‖(P.emb i).toContinuousLinearMap (stripUnitary (P.heat i) t
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap (P.limitHeat η)))) -
      P.limitEmb.toContinuousLinearMap (stripUnitary P.limitHeat t (P.limitHeat η))‖ ≤
      (‖Y i - Y₀‖ + ‖(P.emb i).toContinuousLinearMap ∘L
          cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) (P.heat i) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
        P.limitEmb.toContinuousLinearMap ∘L
          cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) P.limitHeat ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap‖) * ‖η‖ := by
    intro i t η
    have e1 : ∀ z : K i, stripUnitary (P.heat i) t (P.heat i z) =
        cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) (P.heat i) z := by
      intro z
      rw [← ContinuousLinearMap.comp_apply, (hUi i t).1]
    have e2 : stripUnitary P.limitHeat t (P.limitHeat η) =
        cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) P.limitHeat η := by
      rw [← ContinuousLinearMap.comp_apply, (hU₀ t).1]
    have e2' : P.limitEmb.toContinuousLinearMap
          (cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) P.limitHeat η) =
        P.limitEmb.toContinuousLinearMap
          (cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) P.limitHeat
            (ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap
              (P.limitEmb.toContinuousLinearMap η))) := by
      rw [hptJ η]
    have hfirst : (P.emb i).toContinuousLinearMap (stripUnitary (P.heat i) t
          (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
            (P.limitEmb.toContinuousLinearMap (P.limitHeat η)))) =
        (P.emb i).toContinuousLinearMap (stripUnitary (P.heat i) t
          (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
              (P.limitEmb.toContinuousLinearMap (P.limitHeat η)) -
            P.heat i (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
              (P.limitEmb.toContinuousLinearMap η)))) +
        (P.emb i).toContinuousLinearMap
          (cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) (P.heat i)
            (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
              (P.limitEmb.toContinuousLinearMap η))) := by
      rw [← e1, ← map_add, ← map_add, sub_add_cancel]
    have hid : (P.emb i).toContinuousLinearMap (stripUnitary (P.heat i) t
          (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
            (P.limitEmb.toContinuousLinearMap (P.limitHeat η)))) -
        P.limitEmb.toContinuousLinearMap (stripUnitary P.limitHeat t (P.limitHeat η)) =
        (P.emb i).toContinuousLinearMap (stripUnitary (P.heat i) t
          (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
              (P.limitEmb.toContinuousLinearMap (P.limitHeat η)) -
            P.heat i (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
              (P.limitEmb.toContinuousLinearMap η)))) +
        ((P.emb i).toContinuousLinearMap ∘L
            cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) (P.heat i) ∘L
            ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
          P.limitEmb.toContinuousLinearMap ∘L
            cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) P.limitHeat ∘L
            ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap)
          (P.limitEmb.toContinuousLinearMap η) := by
      rw [hfirst, e2, e2', sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
      abel
    rw [hid, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖(P.emb i).toContinuousLinearMap (stripUnitary (P.heat i) t
              (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
                  (P.limitEmb.toContinuousLinearMap (P.limitHeat η)) -
                P.heat i (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
                  (P.limitEmb.toContinuousLinearMap η))))‖
          = ‖ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
                (P.limitEmb.toContinuousLinearMap (P.limitHeat η)) -
              P.heat i (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
                (P.limitEmb.toContinuousLinearMap η))‖ := by
            rw [hnormemb, ContinuousLinearMap.norm_map_of_mem_unitary (hUi i t).2]
        _ ≤ ‖Y i - Y₀‖ * ‖η‖ := hmove i η
    · refine ((ContinuousLinearMap.le_opNorm _ _)).trans_eq ?_
      rw [hnormJ]
  have hd : DenseRange P.limitHeat :=
    (IsSelfAdjoint.of_nonneg P.limitHeat_nonneg).denseRange_of_injective
      P.limitHeat_injective
  have h𝒦 : IsCompact (stripSymbol '' Set.Icc (-T) T) :=
    isCompact_Icc.image continuous_stripSymbol
  have h0𝒦 : ∀ g ∈ stripSymbol '' Set.Icc (-T) T, g 0 = 0 := by
    rintro g ⟨t, -, rfl⟩
    exact stripSymbol_apply_zero t
  intro ε hε
  obtain ⟨η, hη⟩ := Metric.denseRange_iff.mp hd ξ (ε / 4) (by positivity)
  rw [dist_eq_norm] at hη
  set c : ℝ := ‖η‖ + 1 with hcdef
  have hc : 0 < c := by positivity
  have hev1 : ∀ᶠ i in l, ‖Y i - Y₀‖ < ε / (4 * c) :=
    hnorm.eventually_lt_const (by positivity)
  have hev2 : ∀ᶠ i in l, ∀ g ∈ stripSymbol '' Set.Icc (-T) T,
      ‖(P.emb i).toContinuousLinearMap ∘L
            cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) (P.heat i) ∘L
            ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
          P.limitEmb.toContinuousLinearMap ∘L
            cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑g) z.re) P.limitHeat ∘L
            ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap‖ < ε / (4 * c) :=
    P.tendsto_cfc _ h𝒦 h0𝒦 _ (by positivity)
  filter_upwards [hev1, hev2] with i hi1 hi2 t ht
  have hgt : ‖(P.emb i).toContinuousLinearMap ∘L
        cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) (P.heat i) ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
      P.limitEmb.toContinuousLinearMap ∘L
        cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) P.limitHeat ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap‖ < ε / (4 * c) :=
    hi2 _ ⟨t, ht, rfl⟩
  simp only [← LinearIsometry.coe_toContinuousLinearMap]
  have hsplit : (P.emb i).toContinuousLinearMap (stripUnitary (P.heat i) t
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ))) -
      P.limitEmb.toContinuousLinearMap (stripUnitary P.limitHeat t ξ) =
      ((P.emb i).toContinuousLinearMap (stripUnitary (P.heat i) t
          (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
            (P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η)))) -
        P.limitEmb.toContinuousLinearMap (stripUnitary P.limitHeat t (ξ - P.limitHeat η))) +
      ((P.emb i).toContinuousLinearMap (stripUnitary (P.heat i) t
          (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
            (P.limitEmb.toContinuousLinearMap (P.limitHeat η)))) -
        P.limitEmb.toContinuousLinearMap (stripUnitary P.limitHeat t (P.limitHeat η))) := by
    simp only [map_sub]
    abel
  rw [hsplit]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  have b1 : ‖(P.emb i).toContinuousLinearMap (stripUnitary (P.heat i) t
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η)))) -
      P.limitEmb.toContinuousLinearMap (stripUnitary P.limitHeat t (ξ - P.limitHeat η))‖ ≤
      2 * ‖ξ - P.limitHeat η‖ := by
    refine (norm_sub_le _ _).trans ?_
    have e1 : ‖(P.emb i).toContinuousLinearMap (stripUnitary (P.heat i) t
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η))))‖ ≤
        ‖ξ - P.limitHeat η‖ := by
      calc _ = ‖ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
              (P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η))‖ := by
            rw [hnormemb, ContinuousLinearMap.norm_map_of_mem_unitary (hUi i t).2]
        _ ≤ ‖P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η)‖ :=
            (P.emb i).norm_adjoint_toContinuousLinearMap_apply_le _
        _ = ‖ξ - P.limitHeat η‖ := P.limitEmb.norm_map _
    have e2 : ‖P.limitEmb.toContinuousLinearMap
        (stripUnitary P.limitHeat t (ξ - P.limitHeat η))‖ = ‖ξ - P.limitHeat η‖ := by
      rw [hnormJ, ContinuousLinearMap.norm_map_of_mem_unitary (hU₀ t).2]
    rw [e2]
    linarith [e1]
  have b2 := htimes i t η
  have hsecond : (‖Y i - Y₀‖ + ‖(P.emb i).toContinuousLinearMap ∘L
        cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) (P.heat i) ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
      P.limitEmb.toContinuousLinearMap ∘L
        cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) P.limitHeat ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap‖) * ‖η‖ ≤ ε / 2 := by
    have hηc : ‖η‖ ≤ c := by rw [hcdef]; linarith [norm_nonneg η]
    have hsum : ‖Y i - Y₀‖ + ‖(P.emb i).toContinuousLinearMap ∘L
          cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) (P.heat i) ∘L
          ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
        P.limitEmb.toContinuousLinearMap ∘L
          cfc (fun z : ℂ ↦ Set.IccExtend zero_le_one (⇑(stripSymbol t)) z.re) P.limitHeat ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap‖ ≤
        2 * (ε / (4 * c)) := by linarith [hi1.le, hgt.le]
    have step : _ * ‖η‖ ≤ (2 * (ε / (4 * c))) * c :=
      mul_le_mul hsum hηc (norm_nonneg _) (by positivity)
    have hceq : (2 * (ε / (4 * c))) * c = ε / 2 := by field_simp; ring
    linarith [step, hceq.le]
  have := add_le_add b1 b2
  refine lt_of_le_of_lt this ?_
  linarith [hη, hsecond]

end CftAnyons
