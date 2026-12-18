/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FourierInterval
public import CftAnyons.ForMathlib.LpIndicatorProjection

/-! # The Fermi projection on the line -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace lp Real

namespace CftAnyons

private noncomputable def fermiArc (c : ℝ) : Set (AddCircle (1 : ℝ)) :=
  (fun t ↦ (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) t : ℝ)) ⁻¹' Ioc (-(c / 2)) (c / 2)

private theorem measurableSet_fermiArc (c : ℝ) : MeasurableSet (fermiArc c) :=
  measurableSet_Ioc.preimage
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 (-(1 / 2))).measurable)

private noncomputable def fermiFourier :
    Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) (by infer_instance)) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ) :=
  fourierBasis.repr

/-- Conjugate the multiplier of the arc `(-c/2, c/2]` by the period-one Fourier unitary.
The operator is zero for `c ≤ 0` and the identity for `1 ≤ c`. `db: fermi-projection` -/
@[no_expose] noncomputable def fermiProjection (c : ℝ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  fermiFourier.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    Lp.indicatorProjection (measurableSet_fermiArc c) ∘L
    fermiFourier.symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem fermiProjection_apply (c : ℝ) (f : ℓ²(ℤ, ℂ)) :
    fermiProjection c f =
      fermiFourier (Lp.indicatorProjection (measurableSet_fermiArc c) (fermiFourier.symm f)) :=
  rfl

/-- The Fermi projection is self-adjoint and idempotent for every width.
`db: fermi-projection` -/
theorem isStarProjection_fermiProjection (c : ℝ) : IsStarProjection (fermiProjection c) := by
  have hp := Lp.isStarProjection_indicatorProjection
    (μ := @AddCircle.haarAddCircle (1 : ℝ) (by infer_instance)) (measurableSet_fermiArc c)
  constructor
  · ext1 f
    have hf := DFunLike.congr_fun hp.isIdempotentElem.eq (fermiFourier.symm f)
    simpa [fermiProjection_apply] using congrArg fermiFourier hf
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    change ⟪fermiProjection c f, g⟫_ℂ = ⟪f, fermiProjection c g⟫_ℂ
    rw [fermiProjection_apply, fermiProjection_apply, ← fermiFourier.apply_symm_apply g,
      fermiFourier.inner_map_map, ← fermiFourier.apply_symm_apply f, fermiFourier.inner_map_map]
    simp only [LinearIsometryEquiv.symm_apply_apply]
    have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp.isSelfAdjoint)
      (fermiFourier.symm f) (fermiFourier.symm g)
    change ⟪Lp.indicatorProjection (measurableSet_fermiArc c) (fermiFourier.symm f),
      fermiFourier.symm g⟫_ℂ = ⟪fermiFourier.symm f,
      Lp.indicatorProjection (measurableSet_fermiArc c) (fermiFourier.symm g)⟫_ℂ at h
    exact h

/-- For nonpositive width the arc is empty. `db: fermi-projection` -/
theorem fermiProjection_eq_zero {c : ℝ} (hc : c ≤ 0) : fermiProjection c = 0 := by
  have hs : fermiArc c = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := (show _ ∈ Ioc (-(c / 2)) (c / 2) from hx)
    linarith [h.1, h.2]
  ext1 f
  simp [fermiProjection_apply, hs]

/-- At width at least one the arc covers the circle. `db: fermi-projection` -/
theorem fermiProjection_eq_one {c : ℝ} (hc : 1 ≤ c) : fermiProjection c = 1 := by
  have hs : fermiArc c = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have h := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) x).property
    change _ ∈ Ioc (-(c / 2)) (c / 2)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  ext1 f
  simp [fermiProjection_apply, hs]

private theorem integral_fourier_fermiArc {c : ℝ} (hc : c ≤ 1) (h0 : 0 ≤ c) (n : ℤ) :
    (∫ x : AddCircle (1 : ℝ), (fermiArc c).indicator (fourier n) x ∂AddCircle.haarAddCircle) =
      ∫ x in -(c / 2)..(c / 2), fourier n (x : AddCircle (1 : ℝ)) := by
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  rw [← hvol, ← AddCircle.integral_preimage 1 (-(1 / 2)),
    intervalIntegral.integral_of_le (by linarith : -(c / 2) ≤ c / 2)]
  have hs : Ioc (-(c / 2)) (c / 2) ⊆ Ioc (-(1 / 2)) (-(1 / 2) + 1) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  trans ∫ x in Ioc (-(1 / 2)) (-(1 / 2) + 1),
    (Ioc (-(c / 2)) (c / 2)).indicator (fun t : ℝ ↦ fourier n (t : AddCircle (1 : ℝ))) x
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hmem : (x : AddCircle (1 : ℝ)) ∈ fermiArc c ↔ x ∈ Ioc (-(c / 2)) (c / 2) := by
      change ((AddCircle.equivIoc 1 (-(1 / 2)) (x : AddCircle (1 : ℝ)) : ℝ) ∈
        Ioc (-(c / 2)) (c / 2)) ↔ x ∈ Ioc (-(c / 2)) (c / 2)
      rw [AddCircle.equivIoc_coe_eq hx]
    by_cases h : x ∈ Ioc (-(c / 2)) (c / 2) <;> simp [h, hmem]
  · rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hs]

/-- In the site basis the Fermi projection has the sinc kernel, with diagonal value `c`.
`db: fermi-projection` -/
theorem inner_single_fermiProjection_single {c : ℝ} (h0 : 0 < c) (hc : c ≤ 1) (y z : ℤ) :
    ⟪lp.single 2 y 1, fermiProjection c (lp.single 2 z 1)⟫_ℂ =
      if y = z then (c : ℂ) else
        (↑(Real.sin (π * c * (y - z : ℤ)) / (π * (y - z : ℤ))) : ℂ) := by
  rw [lp.inner_single_left, RCLike.inner_apply', map_one, one_mul, fermiProjection_apply]
  change fourierBasis.repr (Lp.indicatorProjection (measurableSet_fermiArc c)
    (fourierBasis.repr.symm (lp.single 2 z 1))) y = _
  rw [HilbertBasis.repr_symm_single, fourierBasis_repr, fourierCoeff]
  have hae : (fourierBasis (T := 1) z : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fourier z := by
    rw [coe_fourierBasis]
    exact coeFn_fourierLp (T := 1) 2 z
  trans ∫ x : AddCircle (1 : ℝ), (fermiArc c).indicator (fourier (z - y)) x ∂AddCircle.haarAddCircle
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_indicatorProjection (measurableSet_fermiArc c) (fourierBasis z),
      hae] with x hx hz
    rw [hx, smul_eq_mul]
    by_cases h : x ∈ fermiArc c
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hz,
        sub_eq_add_neg, fourier_add, mul_comm]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  · rw [integral_fourier_fermiArc hc h0.le, integral_fourier_symmetric]
    by_cases h : y = z
    · simp [h]
    · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm h)), ite_eq_right h]
      rw [show z - y = -(y - z) by omega]
      simp only [Int.cast_neg, mul_neg, Real.sin_neg, neg_div_neg_eq]

end CftAnyons
