/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.MeanValue

/-! # Intertwining estimates for unitary groups -/

@[expose] public section

open NormedSpace

namespace ContinuousLinearMap

private theorem norm_exp_I_smul_le_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (X : V →L[ℂ] V) (hX : IsSelfAdjoint X) (t : ℝ) :
    ‖exp (((t : ℂ) * Complex.I) • X)‖ ≤ 1 := by
  have hs : (t : ℂ) * Complex.I ∈ skewAdjoint ℂ := by
    rw [skewAdjoint.mem_iff]
    simp
  let : NormedAlgebra ℚ (V →L[ℂ] V) := .restrictScalars ℚ ℂ _
  have hu := exp_mem_unitary_of_mem_skewAdjoint (hX.smul_mem_skewAdjoint hs)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hu, one_mul]

/-- The error in intertwining unitary groups is bounded by the absolute elapsed time
times the intertwining defect of their self-adjoint generators. -/
theorem norm_exp_comp_sub_comp_exp_le {V U : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (X : V →L[ℂ] V) (Y : U →L[ℂ] U) (W : V →L[ℂ] U)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (t : ℝ) :
    ‖exp ((-(t : ℂ) * Complex.I) • Y) ∘L W - W ∘L exp ((-(t : ℂ) * Complex.I) • X)‖ ≤
      |t| * ‖Y ∘L W - W ∘L X‖ := by
  let A := Complex.I • Y
  let B := Complex.I • X
  let G (z : ℂ) := exp (z • A) ∘L W ∘L exp (z • -B)
  let dG (z : ℂ) := exp (z • A) ∘L (A ∘L W - W ∘L B) ∘L exp (z • -B)
  have hd (z : ℂ) : HasDerivAt G (dG z) z := by
    have h₁ := hasDerivAt_exp_smul_const A z
    have h₂ := (hasDerivAt_const z W).clm_comp (hasDerivAt_exp_smul_const' (-B) z)
    refine (h₁.clm_comp h₂).congr_deriv ?_
    ext x
    simp [dG, mul_apply_eq_comp, sub_eq_add_neg]
  have hA (s : ℝ) : ‖exp ((s : ℂ) • A)‖ ≤ 1 := by
    simpa only [A, smul_smul] using norm_exp_I_smul_le_one Y hY s
  have hB (s : ℝ) : ‖exp ((s : ℂ) • -B)‖ ≤ 1 := by
    simpa only [B, smul_neg, Complex.ofReal_neg, neg_mul, neg_smul, smul_smul] using
      norm_exp_I_smul_le_one X hX (-s)
  have hD : ‖A ∘L W - W ∘L B‖ = ‖Y ∘L W - W ∘L X‖ := by
    simp only [A, B, smul_comp, comp_smul, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
  have hb (s : ℝ) : ‖dG (s : ℂ)‖ ≤ ‖Y ∘L W - W ∘L X‖ := by
    calc
      _ ≤ ‖exp ((s : ℂ) • A)‖ * (‖A ∘L W - W ∘L B‖ * ‖exp ((s : ℂ) • -B)‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ _ := by
        rw [← hD]
        simpa only [one_mul, mul_one] using
          mul_le_mul (hA s) (mul_le_mul_of_nonneg_left (hB s) (norm_nonneg _))
            (by positivity) zero_le_one
  have hG := Complex.ofRealCLM.range.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (f' := dG) (fun z _ ↦ (hd z).hasDerivWithinAt)
    (fun z hz ↦ by obtain ⟨s, rfl⟩ := hz; exact hb s)
    (Complex.ofRealCLM.range.zero_mem) (show (t : ℂ) ∈ Complex.ofRealCLM.range from ⟨t, rfl⟩)
  have hi : exp (-(t : ℂ) • A) * exp ((t : ℂ) • A) = 1 := by
    let : NormedAlgebra ℚ (U →L[ℂ] U) := .restrictScalars ℚ ℂ _
    rw [neg_smul, ← exp_add_of_commute (Commute.refl ((t : ℂ) • A)).neg_left,
      neg_add_cancel, exp_zero]
  have he : exp (-(t : ℂ) • A) ∘L (G 0 - G (t : ℂ)) =
      exp ((-(t : ℂ) * Complex.I) • Y) ∘L W - W ∘L exp ((-(t : ℂ) * Complex.I) • X) := by
    have hh (x : U) : exp (-(t : ℂ) • A) (exp ((t : ℂ) • A) x) = x :=
      DFunLike.congr_fun hi x
    have hg : G 0 = W := by ext x; simp [G]
    rw [hg]
    ext x
    simp only [G, ContinuousLinearMap.comp_apply, sub_apply, map_sub, hh]
    simp only [A, B, smul_neg, smul_smul, neg_mul, neg_smul]
  rw [← he]
  calc
    _ ≤ ‖exp (-(t : ℂ) • A)‖ * ‖G 0 - G (t : ℂ)‖ := opNorm_comp_le _ _
    _ ≤ ‖G 0 - G (t : ℂ)‖ := by
      exact mul_le_of_le_one_left (norm_nonneg _) (by simpa only [Complex.ofReal_neg] using hA (-t))
    _ ≤ _ := by simpa [norm_sub_rev (G 0), Real.norm_eq_abs, mul_comm] using hG

end ContinuousLinearMap
