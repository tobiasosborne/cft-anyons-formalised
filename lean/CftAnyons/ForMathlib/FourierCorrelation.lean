/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fourier coefficients of translates and correlations

For square integrable functions `f` and `g` on the circle, the Fourier series of the correlation
`t ↦ ∫ s, conj (g s) * f (t + s)` converges at every point to the correlation.
-/

@[expose] public section

open AddCircle MeasureTheory
open scoped ComplexConjugate InnerProductSpace

variable {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℂ}

/-- The Fourier coefficients of a translate. -/
theorem fourierCoeff_comp_add_left (f : AddCircle T → ℂ) (t : AddCircle T) (n : ℤ) :
    fourierCoeff (fun s ↦ f (t + s)) n = fourier n t * fourierCoeff f n := by
  rw [fourierCoeff, fourierCoeff, ← integral_const_mul,
    ← integral_add_left_eq_self (fun s ↦ fourier n t * (fourier (-n) s • f s)) t]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  have h : fourier n t * fourier (-n) (t + s) = fourier (-n) s := by
    simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul, ← mul_assoc]
    rw [← Circle.coe_mul, ← toCircle_add, ← add_smul, add_neg_cancel, zero_smul, toCircle_zero,
      Circle.coe_one, one_mul]
  simp only [smul_eq_mul, ← mul_assoc, h]

/-- The Fourier coefficients of a reflected function. -/
theorem fourierCoeff_comp_neg (f : AddCircle T → ℂ) (n : ℤ) :
    fourierCoeff (fun s ↦ f (-s)) n = fourierCoeff f (-n) := by
  rw [fourierCoeff, fourierCoeff, ← integral_neg_eq_self]
  simp [fourier_apply]

/-- A square integrable function whose Fourier coefficients vanish is zero almost everywhere. -/
theorem MeasureTheory.MemLp.ae_eq_zero_of_fourierCoeff_eq_zero
    (hf : MemLp f 2 AddCircle.haarAddCircle)
    (h : ∀ n, fourierCoeff f n = 0) : f =ᵐ[AddCircle.haarAddCircle] 0 := by
  have h₀ : hf.toLp = 0 := by
    apply fourierBasis.repr.injective
    ext n
    rw [fourierBasis_repr, fourierCoeff_congr_ae hf.coeFn_toLp, h, map_zero]
    rfl
  exact hf.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h₀)

/-- **Parseval's identity** for two square integrable functions on the circle. -/
theorem MeasureTheory.MemLp.hasSum_conj_fourierCoeff_mul (hg : MemLp g 2 AddCircle.haarAddCircle)
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    HasSum (fun n ↦ conj (fourierCoeff g n) * fourierCoeff f n)
      (∫ t, conj (g t) * f t ∂AddCircle.haarAddCircle) := by
  convert! fourierBasis.hasSum_inner_mul_inner hg.toLp hf.toLp using 1
  · ext n
    rw [← inner_conj_symm, ← fourierBasis.repr_apply_apply, ← fourierBasis.repr_apply_apply,
      fourierBasis_repr, fourierBasis_repr, fourierCoeff_congr_ae hf.coeFn_toLp,
      fourierCoeff_congr_ae hg.coeFn_toLp]
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply']

/-- The Fourier series of the correlation of two square integrable functions converges to it at
every point. -/
theorem MeasureTheory.MemLp.hasSum_fourier_correlation (hg : MemLp g 2 AddCircle.haarAddCircle)
    (hf : MemLp f 2 AddCircle.haarAddCircle) (t : AddCircle T) :
    HasSum (fun n ↦ conj (fourierCoeff g n) * fourierCoeff f n * fourier n t)
      (∫ s, conj (g s) * f (t + s) ∂AddCircle.haarAddCircle) := by
  convert! hg.hasSum_conj_fourierCoeff_mul
    (hf.comp_measurePreserving (measurePreserving_add_left AddCircle.haarAddCircle t)) using 1
  ext n
  rw [Function.comp_def, fourierCoeff_comp_add_left]
  ring
