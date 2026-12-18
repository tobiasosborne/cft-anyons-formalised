/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FermiProjection
public import CftAnyons.ForMathlib.IntegerPeriod
public import CftAnyons.ForMathlib.LpBlochTransform
public import CftAnyons.ForMathlib.LpPointwiseIsometry
public import CftAnyons.Results.Modes.RatioBankUnitary
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! # The Fermi projection in Bloch coordinates -/

@[expose] public section

namespace CftAnyons.RatioBank

open Complex MeasureTheory Set
open scoped lp Real ComplexConjugate InnerProductSpace InnerProduct

local notation "Circle1" => AddCircle (1 : ℝ)
local notation "haar" => (@AddCircle.haarAddCircle 1 (by infer_instance))

private noncomputable def representative (t : Circle1) : ℝ :=
  (AddCircle.equivIoc 1 0 t : ℝ)

private theorem measurable_waveVec (n : ℕ) :
    Measurable (planeWaveVec n) := by
  change Measurable (fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ planeWave n x i))
  refine (WithLp.measurable_toLp 2 (Fin n → ℂ)).comp (Measurable.of_eval fun i ↦ ?_)
  unfold planeWave
  fun_prop

variable (p : ℕ) [NeZero p]

private noncomputable def bandWave (α : ℝ) (i : Fin (2 * p)) : EuclideanSpace ℂ (Fin (4 * p)) :=
  planeWaveVec (4 * p) (-(p : ℝ) + i.val + α)

private noncomputable def band (α : ℝ) :=
  Submodule.span ℂ (Set.range (bandWave p α))

omit [NeZero p] in
private theorem band_eq (α : ℝ) (hα : α ∈ Ioc (0 : ℝ) 1) :
    band p α = Submodule.span ℂ {x | ∃ j, (∃ m : ℤ, j = m + α) ∧ -(p : ℝ) < j ∧ j ≤ p ∧
        x = planeWaveVec (4 * p) j} := by
  apply congrArg (Submodule.span ℂ)
  apply Set.ext
  intro x
  constructor
  · rintro ⟨i, rfl⟩
    have hi : (i.val : ℝ) + 1 ≤ 2 * p := by exact_mod_cast i.isLt
    refine ⟨-(p : ℝ) + i.val + α, ⟨-(p : ℤ) + i.val, by push_cast; ring⟩, ?_, ?_, rfl⟩
    · linarith [hα.1, (show (0 : ℝ) ≤ i.val by positivity)]
    · linarith [hα.2]
  · rintro ⟨j, ⟨m, hm⟩, h1, h2, rfl⟩
    have hmlo : -(p : ℤ) ≤ m := by
      by_contra! h
      have hh : (m : ℝ) ≤ -(p : ℝ) - 1 := by exact_mod_cast (show m ≤ -(p : ℤ) - 1 by omega)
      linarith [hα.2]
    have hmhi : m < p := by
      by_contra! h
      have hh : (p : ℝ) ≤ m := by exact_mod_cast h
      linarith [hα.1]
    let i : Fin (2 * p) := ⟨(m + p).toNat, by omega⟩
    have hi : (i.val : ℤ) = m + p := Int.toNat_of_nonneg (by omega)
    have hi' : (i.val : ℝ) = (m : ℝ) + p := by exact_mod_cast hi
    exact ⟨i, by unfold bandWave; congr 1; linarith⟩

private theorem orthonormal_bandWave (α : ℝ) : Orthonormal ℂ (bandWave p α) := by
  obtain ⟨b, hb⟩ := (Modes.orthonormal_planeWave (4 * p) (-(p : ℝ) + α)).1
  let e : Fin (2 * p) → Fin (4 * p) := fun i ↦ ⟨i.val, by omega⟩
  have he : Function.Injective e := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (4 * p) → ℕ) h)
  convert b.orthonormal.comp e he using 1
  funext i
  rw [Function.comp_apply, hb, bandWave]
  congr 1
  change -(p : ℝ) + i.val + α = -(p : ℝ) + α + i.val
  ring

private theorem band_projection_eq_sum (α : ℝ) :
    (band p α).starProjection =
      ∑ i, InnerProductSpace.rankOne ℂ (bandWave p α i) (bandWave p α i) := by
  classical
  let h := orthonormal_bandWave p α
  have he : ((Finset.univ.image (bandWave p α) : Finset _ ) : Set _) =
      Set.range (bandWave p α) := by simp
  rw [band, ← he, (OrthonormalBasis.span h Finset.univ).starProjection_eq_sum_rankOne]
  simp only [OrthonormalBasis.span_apply]
  exact Finset.sum_attach (Finset.univ : Finset (Fin (2 * p)))
    (fun i ↦ InnerProductSpace.rankOne ℂ (bandWave p α i) (bandWave p α i))

end CftAnyons.RatioBank

namespace CftAnyons.RatioBank

open Complex MeasureTheory Set
open scoped lp Real ComplexConjugate InnerProductSpace InnerProduct

local notation "Circle1" => AddCircle (1 : ℝ)
local notation "haar" => (@AddCircle.haarAddCircle 1 (by infer_instance))

variable (p : ℕ) [NeZero p]

private noncomputable def bandReflection (t : Circle1) :
    EuclideanSpace ℂ (Fin (4 * p)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (4 * p)) :=
  (band p (representative t)).reflection

private theorem stronglyMeasurable_rankOne_self {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {f : α → V} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun t ↦ InnerProductSpace.rankOne ℂ (f t) (f t)) := by
  let B := ContinuousLinearMap.smulRightL ℂ V V
  have hB : Continuous (fun q : StrongDual ℂ V × V ↦ B q.1 q.2) := B.continuous₂
  have hdual : StronglyMeasurable (fun t ↦ innerSL ℂ (f t)) :=
    (innerSL ℂ).continuous.comp_stronglyMeasurable hf
  change StronglyMeasurable (fun t ↦ B (innerSL ℂ (f t)) (f t))
  exact hB.comp_stronglyMeasurable (hdual.prodMk hf)

private theorem bandReflection_measurable :
    StronglyMeasurable fun t ↦ (bandReflection p t).toLinearIsometry.toContinuousLinearMap := by
  let V := EuclideanSpace ℂ (Fin (4 * p))
  have hs (t : Circle1) : (bandReflection p t : V →L[ℂ] V) =
      (2 : ℂ) • (band p (representative t)).starProjection - 1 := by
    ext1 v
    change (band p (representative t)).reflection v = _
    rw [Submodule.reflection_apply]
    change 2 • (band p (representative t)).starProjection v - v =
      (2 : ℂ) • (band p (representative t)).starProjection v - v
    simp only [two_smul]
  change StronglyMeasurable (fun t ↦ (bandReflection p t : V →L[ℂ] V))
  simp_rw [hs, band_projection_eq_sum]
  have vmeas (i : Fin (2 * p)) :
      Measurable (fun t : Circle1 ↦ bandWave p (representative t) i) := by
    have hr : Measurable representative :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
    unfold bandWave
    exact (measurable_waveVec _).comp (by fun_prop)
  have hm : StronglyMeasurable (fun t : Circle1 ↦ ∑ i : Fin (2 * p),
      InnerProductSpace.rankOne ℂ (bandWave p (representative t) i)
        (bandWave p (representative t) i)) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      stronglyMeasurable_rankOne_self (vmeas i).stronglyMeasurable
  exact (hm.const_smul (2 : ℂ)).sub stronglyMeasurable_const

private noncomputable def bandMultiplier :
    Lp (EuclideanSpace ℂ (Fin (4 * p))) 2 haar →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin (4 * p))) 2 haar :=
  (1 / 2 : ℂ) • (1 +
    (Lp.pointwiseIsometryEquiv (bandReflection p)
      (bandReflection_measurable p)).toLinearIsometry.toContinuousLinearMap)

private theorem coeFn_bandMultiplier (F : Lp (EuclideanSpace ℂ (Fin (4 * p))) 2 haar) :
    bandMultiplier p F =ᵐ[haar] fun t ↦ (band p (representative t)).starProjection (F t) := by
  let R := Lp.pointwiseIsometryEquiv (μ := haar) (bandReflection p) (bandReflection_measurable p)
  change ⇑((1 / 2 : ℂ) • (F + R F)) =ᵐ[haar] _
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (F + R F), Lp.coeFn_add F (R F),
    Lp.coeFn_pointwiseIsometryEquiv (bandReflection p) (bandReflection_measurable p) F]
    with t ht hu hv
  change R F t = _ at hv
  rw [ht, Pi.smul_apply, hu, Pi.add_apply, hv]
  change (1 / 2 : ℂ) • (F t + (band p (representative t)).reflection (F t)) = _
  rw [Submodule.reflection_apply, add_comm, sub_add_cancel]
  rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, smul_smul]
  norm_num

end CftAnyons.RatioBank

namespace CftAnyons.RatioBank

open Complex MeasureTheory Set intervalIntegral
open scoped lp Real ComplexConjugate InnerProductSpace InnerProduct

local notation "Circle1" => AddCircle (1 : ℝ)
local notation "haar" => (@AddCircle.haarAddCircle 1 (by infer_instance))
local notation "phase" => fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)

variable (p : ℕ) [NeZero p]

private theorem band_term (α : ℝ) (i : Fin (2 * p)) (r s : Fin (4 * p)) (t u : ℤ) :
    let n := (4 * p : ℕ)
    let j := -(p : ℝ) + i.val + α
    let x := ((r : ℕ) : ℤ) + (n : ℤ) * t
    let y := ((s : ℕ) : ℤ) + (n : ℤ) * u
    fourier (t - u) (α : Circle1) * ((bandWave p α i) r * conj ((bandWave p α i) s)) =
      (n : ℂ)⁻¹ * fourier (x - y) ((j / n : ℝ) : Circle1) := by
  dsimp only
  let n : ℕ := 4 * p
  let j : ℝ := -(p : ℝ) + i.val + α
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos (4 * p)
  have hn' : (0 : ℂ) ≠ n := by exact_mod_cast (NeZero.ne (4 * p)).symm
  have hs : (↑((√(n : ℝ))⁻¹) : ℂ) * ↑((√(n : ℝ))⁻¹) = (n : ℂ)⁻¹ := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt hn.le]
    simpa only [Complex.ofReal_natCast] using Complex.ofReal_inv (n : ℝ)
  simp only [bandWave, planeWaveVec_apply, planeWave]
  change fourier (t - u) (α : Circle1) * ( (↑((√(n : ℝ))⁻¹) : ℂ) *
      phase (2 * π * j * r.val / n) * conj ( (↑((√(n : ℝ))⁻¹) : ℂ) *
      phase (2 * π * j * s.val / n))) = _
  rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  simp only [fourier_coe_apply, ofReal_one, div_one]
  rw [show (↑((√(n : ℝ))⁻¹) : ℂ) * phase (2 * π * j * r.val / n) *
        (↑((√(n : ℝ))⁻¹) * cexp (-(↑(2 * π * j * s.val / n) * I))) =
      (n : ℂ)⁻¹ * (phase (2 * π * j * r.val / n) * cexp (-(↑(2 * π * j * s.val / n) * I))) by
    rw [← hs]
    ring]
  rw [mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  let k : ℤ := ((p : ℤ) - (i : ℕ)) * (t - u)
  have hperiod : Complex.exp (k * (2 * π * I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I k
  rw [← mul_one (Complex.exp (2 * ↑π * I * ↑(_ - _ : ℤ) * _)), ← hperiod, ← Complex.exp_add]
  congr 1
  dsimp [k, j, n]
  push_cast
  field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast NeZero.ne p]
  ring

private theorem average_fourier_band (D : ℤ) :
    (∫ α in (0 : ℝ)..1, ∑ i : Fin (2 * p),
      ((4 * p : ℕ) : ℂ)⁻¹ * fourier D
        (((-(p : ℝ) + i.val + α) / (4 * p : ℕ) : ℝ) : Circle1)) =
      ∫ x in -((1 : ℝ) / 4)..((1 : ℝ) / 4), fourier D (x : Circle1) := by
  let n : ℕ := 4 * p
  let f := fun x : ℝ ↦ fourier D (x : Circle1)
  have hf : Continuous f := (fourier D).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let g := fun x : ℝ ↦ f (x / n)
  have hg : Continuous g := hf.comp (continuous_id.div_const _)
  let a := fun k : ℕ ↦ -(p : ℝ) + k
  change (∫ α in (0 : ℝ)..1, ∑ i : Fin (2 * p), (n : ℂ)⁻¹ * g (a i.val + α)) = _
  simp_rw [← Finset.mul_sum, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have hs (i : ℕ) : (∫ α in (0 : ℝ)..1, g (a i + α)) =
        ∫ x in a i..a (i + 1), g x := by
      rw [intervalIntegral.integral_comp_add_left]
      simp [a, add_assoc]
    simp_rw [hs]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ∫ x in a i..a (i + 1), g x),
      intervalIntegral.sum_integral_adjacent_intervals
      (fun _ _ ↦ hg.intervalIntegrable _ _)]
    change (n : ℂ)⁻¹ * (∫ x in a 0..a (2*p), f (x / n)) = _
    rw [intervalIntegral.integral_comp_div (f := f) hn.ne']
    have h₀ : a 0 / n = -(1 / 4 : ℝ) := by
      dsimp [a, n]
      push_cast
      field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast NeZero.ne p]
      ring
    have h₁ : a (2*p) / n = (1 / 4 : ℝ) := by
      dsimp [a, n]
      push_cast
      field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast NeZero.ne p]
      ring
    rw [h₀, h₁, Complex.real_smul, Complex.ofReal_natCast, ← mul_assoc,
      inv_mul_cancel₀ (show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne'), one_mul]
  · intro i _
    exact (hg.comp (continuous_const.add continuous_id)).intervalIntegrable _ _

end CftAnyons.RatioBank

namespace CftAnyons.RatioBank

open Complex MeasureTheory Set intervalIntegral
open scoped lp Real ComplexConjugate InnerProductSpace InnerProduct

local notation "Circle1" => AddCircle (1 : ℝ)
local notation "haar" => (@AddCircle.haarAddCircle 1 (by infer_instance))

variable (p : ℕ) [NeZero p]

private noncomputable def standardBloch :=
  Lp.blochTransform (Int.periodEquiv (4 * p))

private noncomputable def bandLine : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  (standardBloch p).symm.toLinearIsometry.toContinuousLinearMap ∘L bandMultiplier p ∘L
    (standardBloch p).toLinearIsometry.toContinuousLinearMap

private theorem inner_bandLine_periods (r s : Fin (4 * p)) (t u : ℤ) :
    let x := (Int.periodEquiv (4 * p)).symm (r,t)
    let y := (Int.periodEquiv (4 * p)).symm (s,u)
    ⟪lp.single 2 x 1, bandLine p (lp.single 2 y 1)⟫_ℂ =
      ∫ v in -(1 / 4 : ℝ)..(1 / 4 : ℝ), fourier (x - y) (v : Circle1) := by
  let x := (Int.periodEquiv (4 * p)).symm (r,t)
  let y := (Int.periodEquiv (4 * p)).symm (s,u)
  change ⟪lp.single 2 x 1, bandLine p (lp.single 2 y 1)⟫_ℂ = _
  have hx : Int.periodEquiv (4 * p) x = (r,t) := Equiv.apply_symm_apply _ _
  have hy : Int.periodEquiv (4 * p) y = (s,u) := Equiv.apply_symm_apply _ _
  rw [← (standardBloch p).inner_map_map]
  change ⟪standardBloch p (lp.single 2 x 1),
    standardBloch p ((standardBloch p).symm (bandMultiplier p
      (standardBloch p (lp.single 2 y 1))))⟫_ℂ = _
  rw [LinearIsometryEquiv.apply_symm_apply, L2.inner_def]
  let g (v : Circle1) : ℂ := fourier (t - u) v *
    ((band p (representative v)).starProjection (EuclideanSpace.single s 1)) r
  trans ∫ v : Circle1, g v ∂haar
  · apply MeasureTheory.integral_congr_ae
    have hr := Lp.coeFn_blochTransform_single (Int.periodEquiv (4 * p)) x
    have hs := Lp.coeFn_blochTransform_single (Int.periodEquiv (4 * p)) y
    rw [hx] at hr
    rw [hy] at hs
    let F := standardBloch p (lp.single 2 y 1)
    filter_upwards [hr, hs, coeFn_bandMultiplier p F] with v h₁ h₂ h₃
    change ⟪standardBloch p (lp.single 2 x 1) v, bandMultiplier p F v⟫_ℂ = g v
    change standardBloch p (lp.single 2 x 1) v = _ at h₁
    change F v = _ at h₂
    have hsmul : EuclideanSpace.single s (fourier (-u) v) =
        fourier (-u) v • EuclideanSpace.single s 1 := by
      ext i
      by_cases h : i = s <;> simp [h]
    rw [h₁, h₃, h₂, hsmul, map_smul, EuclideanSpace.inner_single_left,
      PiLp.smul_apply, smul_eq_mul, ← fourier_neg, neg_neg]
    simp only [g]
    rw [sub_eq_add_neg, fourier_add, mul_assoc]
  · have hvol : (volume : Measure Circle1) = haar := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      simp
    rw [← hvol, ← AddCircle.intervalIntegral_preimage 1 0, zero_add]
    rw [← average_fourier_band p (x - y)]
    apply intervalIntegral.integral_congr_ae'
    · filter_upwards with α hα
      have ha : α ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using hα
      have hr : representative (α : Circle1) = α := by
        unfold representative
        rw [AddCircle.equivIoc_coe_eq ha]
      simp only [g]
      rw [hr, band_projection_eq_sum, sum_apply]
      let ev := PiLp.proj 2 (𝕜 := ℂ) (β := fun _ : Fin (4 * p) ↦ ℂ) r
      change fourier (t - u) (α : Circle1) * ev (∑ i, _) = _
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_right,
        one_mul]
      change fourier (t - u) (α : Circle1) *
        (conj (bandWave p α i s) * bandWave p α i r) = _
      rw [mul_comm (conj _)]
      exact band_term p α i r s t u
    · filter_upwards with α hα
      exact (not_lt_of_ge zero_le_one (hα.1.trans_le hα.2)).elim


private theorem bandLine_eq_fermi : bandLine p = fermiProjection (1 / 2) := by
  apply lp.ext_matrix_entries
  intro x y
  obtain ⟨⟨r,t⟩, rfl⟩ := (Int.periodEquiv (4 * p)).symm.surjective x
  obtain ⟨⟨s,u⟩, rfl⟩ := (Int.periodEquiv (4 * p)).symm.surjective y
  rw [inner_bandLine_periods, inner_single_fermiProjection_single (by norm_num) (by norm_num)]
  let x := (Int.periodEquiv (4 * p)).symm (r,t)
  let y := (Int.periodEquiv (4 * p)).symm (s,u)
  rw [show (1 / 4 : ℝ) = (1 / 2) / 2 by norm_num]
  change (∫ v in -((1 / 2 : ℝ) / 2)..((1 / 2 : ℝ) / 2),
    fourier (x - y) (v : Circle1)) = _
  change _ = (if x = y then (↑(1 / 2 : ℝ) : ℂ) else
    (↑(Real.sin (π * (1 / 2) * (x - y : ℤ)) / (π * (x - y : ℤ))) : ℂ))
  rw [integral_fourier_symmetric]
  by_cases h : x = y
  · rw [h, sub_self, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (sub_ne_zero.mpr h), ite_eq_right h]

private theorem coeFn_bloch_fermi_band (f : ℓ²(ℤ, ℂ)) :
    standardBloch p (fermiProjection (1 / 2) f) =ᵐ[haar] fun t ↦
      (band p (representative t)).starProjection (standardBloch p f t) := by
  rw [← bandLine_eq_fermi p]
  change standardBloch p ((standardBloch p).symm
    (bandMultiplier p (standardBloch p f))) =ᵐ[haar] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact coeFn_bandMultiplier p (standardBloch p f)

/-- Under the period transform the line Fermi projection acts on the span of the
retained fine waves at each twist. `module: ratio-bank-line.fermi` -/
theorem coeFn_bloch_fermi (f : ℓ²(ℤ, ℂ)) :
    Lp.blochTransform (Int.periodEquiv (4 * p)) (fermiProjection (1 / 2) f) =ᵐ[haar] fun t ↦
      let α := (AddCircle.equivIoc 1 0 t : ℝ)
      (Submodule.span ℂ {x | ∃ j, (∃ m : ℤ, j = m + α) ∧ -(p : ℝ) < j ∧ j ≤ p ∧
        x = planeWaveVec (4 * p) j}).starProjection
          (Lp.blochTransform (Int.periodEquiv (4 * p)) f t) := by
  filter_upwards [coeFn_bloch_fermi_band p f] with t ht
  have hα : representative t ∈ Ioc (0 : ℝ) 1 := by
    change ↑(AddCircle.equivIoc 1 0 t) ∈ Ioc (0 : ℝ) 1
    simpa only [zero_add] using (AddCircle.equivIoc 1 0 t).property
  rw [band_eq p _ hα] at ht
  exact ht

end CftAnyons.RatioBank
