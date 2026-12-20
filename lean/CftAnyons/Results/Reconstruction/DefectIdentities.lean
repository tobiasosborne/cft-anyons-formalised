/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CfcFiniteSpectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The identities for `d₁ d₀` and `d₂ d₁` at one refinement step with arbitrary defect

Module `defect-identities`. Let `D` and `D'` be operators on a coarse and a fine space, `V` a
map from the first to the second and `E = D' V - V D` the defect. The components of `d₁ d₀` and
`d₂ d₁` of the relative deformation complex at one refinement step are given by explicit
expressions in `E`: the generator component of `d₁ d₀` is `t E + α₁ E - E α₀`, its isometry
and puncture components vanish, the isometry component of `d₂ d₁` is `E† v - v† E` and its
puncture component vanishes. Both nonzero expressions are bounded by the weighted norm
`‖E W_p‖`, with `W_p = (1 + |D|) ^ (-p)` given by the real functional calculus.

## Main results

* `CftAnyons.refinement_d1_d0_generator`, `CftAnyons.refinement_d1_d0_isometry`,
  `CftAnyons.refinement_d1_d0_puncture`: the three components of `d₁ d₀`.
* `CftAnyons.sub_sum_comp_eq_zero_of_intertwines`: an intertwiner of the puncture projections
  is block diagonal.
* `CftAnyons.refinement_d2_d1_isometry`, `CftAnyons.refinement_d2_d1_puncture`: the two
  components of `d₂ d₁`.
* `CftAnyons.norm_refinement_d1_d0_comp_le`, `CftAnyons.norm_comp_refinement_d2_d1_comp_le`:
  the weighted bounds.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H

/-- The generator component of `d₁ d₀`: with `v = α₁ V - V α₀` and `α₀`, `α₁` commuting with
`D`, `D'`, `(t D') V - V (t D) + D' v - v D = t E + α₁ E - E α₀` for `E = D' V - V D`.

`module: defect-identities.first_generator` -/
theorem refinement_d1_d0_generator {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (V : K →L[ℂ] K') (t : ℝ) (α₀ : K →L[ℂ] K) (α₁ : K' →L[ℂ] K') (hα₀D : Commute α₀ D)
    (hα₁D : Commute α₁ D') :
    (t • D') ∘L V - V ∘L (t • D) + D' ∘L (α₁ ∘L V - V ∘L α₀) - (α₁ ∘L V - V ∘L α₀) ∘L D =
      t • (D' ∘L V - V ∘L D) + α₁ ∘L (D' ∘L V - V ∘L D) - (D' ∘L V - V ∘L D) ∘L α₀ := by
  have h₀ : ∀ x, α₀ (D x) = D (α₀ x) := fun x ↦ congr($(hα₀D.eq) x)
  have h₁ : ∀ x, α₁ (D' x) = D' (α₁ x) := fun x ↦ congr($(hα₁D.eq) x)
  ext x
  simp [h₀, h₁, smul_sub]
  abel

/-- The isometry component of `d₁ d₀`: for `V† V = 1` and skew-adjoint `α₀`, `α₁`, the map
`v = α₁ V - V α₀` satisfies `V† v + v† V = 0`.

`module: defect-identities.first_isometry` -/
theorem refinement_d1_d0_isometry {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [FiniteDimensional ℂ K'] (V : K →L[ℂ] K') (hV : V† ∘L V = 1) (α₀ : K →L[ℂ] K)
    (α₁ : K' →L[ℂ] K') (hα₀ : α₀† = -α₀) (hα₁ : α₁† = -α₁) :
    V† ∘L (α₁ ∘L V - V ∘L α₀) + (α₁ ∘L V - V ∘L α₀)† ∘L V = 0 := by
  have hV' : ∀ x, (V†) (V x) = x := fun x ↦ congr($hV x)
  ext x
  simp [ContinuousLinearMap.adjoint_comp, hα₀, hα₁, hV']

/-- For idempotents `P i` summing to `1` and any `P' i`, a map `Y` with `Y P i = P' i Y` for
every `i` satisfies `Y = ∑ i, P' i Y P i`.

`module: defect-identities.diagonal` -/
theorem sub_sum_comp_eq_zero_of_intertwines {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] {ι : Type*}
    [Fintype ι] (P : ι → K →L[ℂ] K) (P' : ι → K' →L[ℂ] K') (hP : ∀ i, P i ∘L P i = P i)
    (hsum : ∑ i, P i = 1) (Y : K →L[ℂ] K') (hY : ∀ i, Y ∘L P i = P' i ∘L Y) :
    Y - ∑ i, P' i ∘L Y ∘L P i = 0 := by
  have h (i) : P' i ∘L Y ∘L P i = Y ∘L P i := by
    rw [← ContinuousLinearMap.comp_assoc, ← hY, ContinuousLinearMap.comp_assoc, hP]
  simp_rw [h, ← ContinuousLinearMap.comp_finsetSum, hsum, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id, sub_self]

/-- The puncture component of `d₁ d₀`: `v = α₁ V - V α₀` is block diagonal when `V`
intertwines the puncture projections and `α₀`, `α₁` commute with them.

`module: defect-identities.first_puncture` -/
theorem refinement_d1_d0_puncture {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] (V : K →L[ℂ] K') {ι : Type*} [Fintype ι]
    (P : ι → K →L[ℂ] K) (P' : ι → K' →L[ℂ] K') (hP : ∀ i, P i ∘L P i = P i)
    (hsum : ∑ i, P i = 1) (hVP : ∀ i, V ∘L P i = P' i ∘L V) (α₀ : K →L[ℂ] K)
    (α₁ : K' →L[ℂ] K') (hα₀P : ∀ i, Commute α₀ (P i)) (hα₁P : ∀ i, Commute α₁ (P' i)) :
    (α₁ ∘L V - V ∘L α₀) - ∑ i, P' i ∘L (α₁ ∘L V - V ∘L α₀) ∘L P i = 0 := by
  refine sub_sum_comp_eq_zero_of_intertwines P P' hP hsum _ fun i ↦ ?_
  have h₀ : α₀ ∘L P i = P i ∘L α₀ := (hα₀P i).eq
  have h₁ : α₁ ∘L P' i = P' i ∘L α₁ := (hα₁P i).eq
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_assoc, hVP, h₀]
  simp only [← ContinuousLinearMap.comp_assoc, hVP, h₁]

/-- The isometry component of `d₂ d₁`: with `X = A' V - V A + D' v - v D` and
`J = V† v + v† V`, `V† X - X† V - [D, J] = E† v - v† E` for `E = D' V - V D`.

`module: defect-identities.second_isometry` -/
theorem refinement_d2_d1_isometry {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (hD : IsSelfAdjoint D)
    (hD' : IsSelfAdjoint D') (V : K →L[ℂ] K') (hV : V† ∘L V = 1) (A : K →L[ℂ] K)
    (A' : K' →L[ℂ] K') (hA : IsSelfAdjoint A) (hA' : IsSelfAdjoint A') (v : K →L[ℂ] K') :
    V† ∘L (A' ∘L V - V ∘L A + D' ∘L v - v ∘L D) - (A' ∘L V - V ∘L A + D' ∘L v - v ∘L D)† ∘L V -
        (D ∘L (V† ∘L v + v† ∘L V) - (V† ∘L v + v† ∘L V) ∘L D) =
      (D' ∘L V - V ∘L D)† ∘L v - v† ∘L (D' ∘L V - V ∘L D) := by
  have hV' : ∀ x, (V†) (V x) = x := fun x ↦ congr($hV x)
  ext x
  simp [ContinuousLinearMap.adjoint_comp, hV', hD.adjoint_eq, hD'.adjoint_eq, hA.adjoint_eq,
    hA'.adjoint_eq]
  abel

/-- The puncture component of `d₂ d₁`: with `q Y = Y - ∑ i, P' i Y P i` and
`X = A' V - V A + D' v - v D`, `q X - D' q v + q v D = 0`.

`module: defect-identities.second_puncture` -/
theorem refinement_d2_d1_puncture {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (V : K →L[ℂ] K') {ι : Type*} [Fintype ι] (P : ι → K →L[ℂ] K) (P' : ι → K' →L[ℂ] K')
    (hP : ∀ i, P i ∘L P i = P i) (hsum : ∑ i, P i = 1) (hVP : ∀ i, V ∘L P i = P' i ∘L V)
    (hDP : ∀ i, Commute D (P i)) (hDP' : ∀ i, Commute D' (P' i)) (A : K →L[ℂ] K)
    (A' : K' →L[ℂ] K') (hAP : ∀ i, Commute A (P i)) (hAP' : ∀ i, Commute A' (P' i))
    (v : K →L[ℂ] K') :
    ((A' ∘L V - V ∘L A + D' ∘L v - v ∘L D) -
        ∑ i, P' i ∘L (A' ∘L V - V ∘L A + D' ∘L v - v ∘L D) ∘L P i) -
        D' ∘L (v - ∑ i, P' i ∘L v ∘L P i) + (v - ∑ i, P' i ∘L v ∘L P i) ∘L D = 0 := by
  have hq := sub_sum_comp_eq_zero_of_intertwines P P' hP hsum (A' ∘L V - V ∘L A) fun i ↦ by
    have h₀ : A ∘L P i = P i ∘L A := (hAP i).eq
    have h₁ : A' ∘L P' i = P' i ∘L A' := (hAP' i).eq
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc, hVP, h₀]
    simp only [← ContinuousLinearMap.comp_assoc, hVP, h₁]
  have h₀ (i) : P' i ∘L (D' ∘L v) ∘L P i = D' ∘L (P' i ∘L v ∘L P i) := by
    simp only [← ContinuousLinearMap.comp_assoc]
    rw [show P' i ∘L D' = D' ∘L P' i from (hDP' i).eq.symm]
  have h₁ (i) : P' i ∘L (v ∘L D) ∘L P i = (P' i ∘L v ∘L P i) ∘L D := by
    simp only [ContinuousLinearMap.comp_assoc]
    rw [show D ∘L P i = P i ∘L D from (hDP i).eq]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h₀, h₁, ← ContinuousLinearMap.comp_finsetSum,
    ← ContinuousLinearMap.finsetSum_comp] at hq ⊢
  rw [← sub_eq_zero.mp hq] at *
  abel

/-- The weighted bound on the generator component of `d₁ d₀`:
`‖(t E + α₁ E - E α₀) W_p‖ ≤ (|t| + ‖α₁‖ + ‖α₀‖) ‖E W_p‖` when `α₀` commutes with `D`.
`D` is meant self-adjoint; otherwise `W_p = 0` in Mathlib's calculus and the bound is trivial.

`module: defect-identities.first_bound` -/
theorem norm_refinement_d1_d0_comp_le {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] (D : K →L[ℂ] K) (p : ℕ) (E : K →L[ℂ] K')
    (t : ℝ) (α₀ : K →L[ℂ] K) (α₁ : K' →L[ℂ] K') (hα₀D : Commute α₀ D) :
    ‖(t • E + α₁ ∘L E - E ∘L α₀) ∘L cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ ≤
      (|t| + ‖α₁‖ + ‖α₀‖) * ‖E ∘L cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ := by
  set W := cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D
  have hs : (spectrum ℝ D).Finite := by
    rw [← spectrum.preimage_algebraMap ℂ]
    exact D.finite_spectrum.preimage (FaithfulSMul.algebraMap_injective ℝ ℂ).injOn
  have hW : α₀ ∘L W = W ∘L α₀ := (Commute.cfc_of_finite_spectrum hs hα₀D _).eq
  have h : (t • E + α₁ ∘L E - E ∘L α₀) ∘L W =
      t • (E ∘L W) + α₁ ∘L (E ∘L W) - (E ∘L W) ∘L α₀ := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, hW]
  rw [h]
  calc _ ≤ ‖t • (E ∘L W)‖ + ‖α₁ ∘L (E ∘L W)‖ + ‖(E ∘L W) ∘L α₀‖ :=
        norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ ≤ |t| * ‖E ∘L W‖ + ‖α₁‖ * ‖E ∘L W‖ + ‖E ∘L W‖ * ‖α₀‖ := by
        gcongr
        · rw [norm_smul, Real.norm_eq_abs]
        · exact ContinuousLinearMap.opNorm_comp_le _ _
        · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by ring

/-- The weighted bound on the isometry component of `d₂ d₁`:
`‖W_p (E† v - v† E) W_p‖ ≤ 2 ‖v‖ ‖E W_p‖`.
`D` is meant self-adjoint; otherwise `W_p = 0` in Mathlib's calculus and the bound is trivial.

`module: defect-identities.second_bound` -/
theorem norm_comp_refinement_d2_d1_comp_le {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K)
    (p : ℕ) (E v : K →L[ℂ] K') :
    ‖cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D ∘L (E† ∘L v - v† ∘L E) ∘L
        cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ ≤
      2 * ‖v‖ * ‖E ∘L cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D‖ := by
  set W := cfc (fun x : ℝ ↦ ((1 + |x|) ^ p)⁻¹) D
  have hWsa : IsSelfAdjoint W := cfc_predicate _ D
  have hW1 : ‖W‖ ≤ 1 := norm_cfc_le zero_le_one fun x _ ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg x]))
  have h : W ∘L (E† ∘L v - v† ∘L E) ∘L W = (E ∘L W)† ∘L (v ∘L W) - (W ∘L v†) ∘L (E ∘L W) := by
    rw [ContinuousLinearMap.adjoint_comp, hWsa.adjoint_eq]
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_assoc]
  have hvW : ‖v ∘L W‖ ≤ ‖v‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hW1)
  have hWv : ‖W ∘L v†‖ ≤ ‖v‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hW1)
  rw [h]
  calc _ ≤ ‖(E ∘L W)†‖ * ‖v ∘L W‖ + ‖W ∘L v†‖ * ‖E ∘L W‖ :=
        norm_sub_le_of_le (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ ‖E ∘L W‖ * ‖v‖ + ‖v‖ * ‖E ∘L W‖ := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
    _ = _ := by ring

end CftAnyons
