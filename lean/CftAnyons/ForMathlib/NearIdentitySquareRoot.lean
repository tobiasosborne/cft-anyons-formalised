/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Square roots of operators close to the identity -/

@[expose] public section

/-- If a positive element has norm at most `r < 1`, the positive square root of its
complement has an inverse, commutes with the same elements, and differs from `1`
in norm by at most `r`. -/
theorem CStarAlgebra.exists_sqrt_inverse_one_sub {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (a : A) (ha : 0 ≤ a)
    (r : ℝ) (hr : ‖a‖ ≤ r) (hr₁ : r < 1) :
    ∃ d c : A, d * d = 1 - a ∧ d * c = 1 ∧ c * d = 1 ∧ IsSelfAdjoint c ∧
      (∀ b, Commute (1 - a) b → Commute c b) ∧ ‖1 - d‖ ≤ r := by
  let y := 1 - a
  have hy : IsSelfAdjoint y := (show IsSelfAdjoint (1 : A) from star_one A).sub (.of_nonneg ha)
  have hlo : algebraMap ℝ A (1 - r) ≤ y := by
    have hle := (CStarAlgebra.norm_le_iff_le_algebraMap a ((norm_nonneg _).trans hr) ha).mp hr
    simpa only [y, map_sub, map_one] using sub_le_sub_left hle (1 : A)
  have hhi : y ≤ 1 := sub_le_self _ ha
  have hlo' := (algebraMap_le_iff_le_spectrum hy).mp hlo
  have hhi' := (le_algebraMap_iff_spectrum_le hy).mp
    (show y ≤ algebraMap ℝ A 1 by simpa only [map_one] using hhi)
  have hpos (x : ℝ) (hx : x ∈ spectrum ℝ y) : 0 < x :=
    (sub_pos.mpr hr₁).trans_le (hlo' x hx)
  let s : ℝ → ℝ := Real.sqrt
  let t (x : ℝ) := (Real.sqrt x)⁻¹
  have hs : ContinuousOn s (spectrum ℝ y) := Real.continuous_sqrt.continuousOn
  have ht : ContinuousOn t (spectrum ℝ y) :=
    hs.inv₀ fun x hx ↦ (Real.sqrt_pos.2 (hpos x hx)).ne'
  let d := cfc s y
  let c := cfc t y
  have hdc : d * c = 1 := by
    change cfc s y * cfc t y = 1
    rw [← cfc_mul s t y hs ht, ← cfc_const_one ℝ y hy]
    exact cfc_congr fun x hx ↦ mul_inv_cancel₀ (Real.sqrt_pos.2 (hpos x hx)).ne'
  refine ⟨d, c, ?_, hdc, ?_, .cfc, fun b hb ↦ hb.cfc_real t, ?_⟩
  · change cfc s y * cfc s y = y
    rw [← cfc_mul s s y hs hs]
    conv_rhs => rw [← cfc_id ℝ y hy]
    exact cfc_congr fun x hx ↦ Real.mul_self_sqrt (hpos x hx).le
  · change cfc t y * cfc s y = 1
    rw [← cfc_mul t s y ht hs, ← cfc_const_one ℝ y hy]
    exact cfc_congr fun x hx ↦ inv_mul_cancel₀ (Real.sqrt_pos.2 (hpos x hx)).ne'
  · change ‖1 - cfc s y‖ ≤ r
    rw [← cfc_const_one ℝ y hy, ← cfc_sub _ _ y continuousOn_const hs]
    refine norm_cfc_le ((norm_nonneg _).trans hr) fun x hx ↦ ?_
    have h₁ : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt (hhi' x hx)
    have h₂ : x ≤ Real.sqrt x := Real.le_sqrt_self_iff.mpr (hhi' x hx)
    change ‖1 - Real.sqrt x‖ ≤ r
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
    linarith [hlo' x hx]

open scoped InnerProduct

namespace ContinuousLinearMap

/-- The Gram operators of the two orthogonal projections of a map add to its Gram operator. -/
theorem adjoint_comp_projection_gram_add {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : H →L[ℂ] K) (Q : K →L[ℂ] K) (hQ : IsStarProjection Q) :
    (Q ∘L U)† ∘L (Q ∘L U) + ((1 - Q) ∘L U)† ∘L ((1 - Q) ∘L U) = U† ∘L U := by
  have gram (P : K →L[ℂ] K) (hP : IsStarProjection P) :
      (P ∘L U)† ∘L (P ∘L U) = U† ∘L P ∘L U := by
    rw [adjoint_comp, hP.isSelfAdjoint.adjoint_eq, comp_assoc, ← comp_assoc P P]
    exact congrArg (fun A : K →L[ℂ] K ↦ U† ∘L A ∘L U) hP.isIdempotentElem.eq
  rw [gram Q hQ, gram (1 - Q) hQ.one_sub, ← comp_add, ← add_comp, add_sub_cancel, one_def, id_comp]

/-- If the Gram operator of `M` differs from a projection by the Gram operator of a
strict contraction `W` on that projection, a right correction gives a partial isometry.
The right correction commutes with operators commuting with the Gram operator of `W`. -/
theorem exists_polar_correction {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M W : H →L[ℂ] K) (P : H →L[ℂ] H) (hP : IsStarProjection P)
    (hWP : W ∘L P = W) (hGram : M† ∘L M = P - W† ∘L W)
    (ε : ℝ) (hε : 0 ≤ ε) (hε₁ : ε < 1) (hW : ‖W‖ ≤ ε) :
    ∃ C : H →L[ℂ] H, (M ∘L C)† ∘L (M ∘L C) = P ∧
      (∀ R, Commute (W† ∘L W) R → Commute C R) ∧ ‖M ∘L C - M‖ ≤ ε ^ 2 := by
  let A := W† ∘L W
  have hA : 0 ≤ A := by
    rw [le_def, sub_zero]
    exact isPositive_adjoint_comp_self W
  have hn : ‖A‖ ≤ ε ^ 2 := by
    change ‖W† ∘L W‖ ≤ ε ^ 2
    rw [norm_adjoint_comp_self, pow_two]
    exact mul_le_mul hW hW (norm_nonneg _) hε
  obtain ⟨D, C, hD, hDC, hCD, hC, hcomm, hclose⟩ :=
    CStarAlgebra.exists_sqrt_inverse_one_sub A hA (ε ^ 2) hn (by nlinarith)
  have hleft : P ∘L W† = W† := by
    simpa only [adjoint_comp, hP.isSelfAdjoint.adjoint_eq] using congrArg adjoint hWP
  have hAP : A * P = A := by
    change (W† ∘L W) ∘L P = _
    rw [comp_assoc, hWP]
  have hPA : P * A = A := by
    change P ∘L (W† ∘L W) = _
    rw [← comp_assoc, hleft]
  have hAPcomm : Commute A P := hAP.trans hPA.symm
  have hCP : Commute C P := hcomm P ((Commute.one_left P).sub_left hAPcomm)
  let T := M ∘L C
  have hT : T† ∘L T = P := by
    change (M ∘L C)† ∘L (M ∘L C) = P
    rw [adjoint_comp, hC.adjoint_eq, comp_assoc C, ← comp_assoc (M†) M C, hGram]
    change C * (P - A) * C = P
    have hPY : P * (1 - A) = P - A := by rw [mul_sub, mul_one, hPA]
    calc
      C * (P - A) * C = P * (C * (D * D) * C) := by
        rw [← hPY, ← hD, ← mul_assoc C P, hCP.eq]
        simp only [mul_assoc]
      _ = P := by simp only [mul_assoc, hDC, mul_one, hCD]
  have hTnorm : ‖T‖ ≤ 1 := by
    have h := T.norm_adjoint_comp_self
    rw [hT] at h
    nlinarith [hP.norm_le P, norm_nonneg T]
  have hTD : T ∘L D = M := by
    change (M ∘L C) ∘L D = M
    rw [comp_assoc]
    change M ∘L (C * D) = M
    rw [hCD]
    ext x
    rfl
  refine ⟨C, hT, fun R hR ↦ hcomm R ((Commute.one_left R).sub_left hR), ?_⟩
  change ‖T - M‖ ≤ ε ^ 2
  calc
    ‖T - M‖ = ‖T ∘L (1 - D)‖ := by rw [comp_sub, hTD]; rfl
    _ ≤ ‖T‖ * ‖1 - D‖ := opNorm_comp_le _ _
    _ ≤ ε ^ 2 := (mul_le_of_le_one_left (norm_nonneg _) hTnorm).trans hclose

end ContinuousLinearMap
