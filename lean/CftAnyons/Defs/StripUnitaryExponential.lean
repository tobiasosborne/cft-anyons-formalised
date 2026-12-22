/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StripUnitary
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import CftAnyons.ForMathlib.CfcFiniteSpectrum
import CftAnyons.ForMathlib.HeatTrace
import CftAnyons.ForMathlib.OperatorExponential
import CftAnyons.ForMathlib.UnitaryExponential

/-!
# Strip unitaries of finite-dimensional heats

In finite dimension the strip unitary of the heat `exp (-H)` is the real time evolution of `H`.
-/

@[expose] public section

open NormedSpace ContinuousLinearMap Module

namespace CftAnyons

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- An eigenvector of an operator is an eigenvector of its heat. -/
theorem exp_neg_apply_eigenvector (H : E →L[ℂ] E) {e : ℝ} {x : E}
    (hx : H x = (e : ℂ) • x) : exp (-H) x = (Real.exp (-e) : ℂ) • x := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul] using
    exp_neg_smul_apply_of_apply_eq_smul H 1 x e hx

/-- The strip unitary at time `t` of the heat `exp (-H)` is `exp (i t H)`. `db: strip-unitary` -/
theorem stripUnitary_exp_neg [CompleteSpace E] (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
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

/-- The strip unitary at time `t` of the shifted heat `exp (-(H + δ))` is `exp (i t H)` up to the
phase `exp (i t δ)`. `db: strip-unitary` -/
theorem stripUnitary_exp_neg_add [CompleteSpace E] (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (δ : ℝ)
    (hX : 0 ≤ exp (-(H + (δ : ℂ) • (1 : E →L[ℂ] E)))) (t : ℝ) :
    stripUnitary (exp (-(H + (δ : ℂ) • 1))) t =
      Complex.exp (Complex.I * (t * δ : ℝ)) • exp (((t : ℂ) * Complex.I) • H) := by
  have hs : IsSelfAdjoint (H + (δ : ℂ) • (1 : E →L[ℂ] E)) :=
    hH.add (IsSelfAdjoint.smul (R := ℂ) (Complex.conj_ofReal δ) (IsSelfAdjoint.one _))
  rw [stripUnitary_exp_neg _ hs hX, exp_I_smul_add_smul_one]

end CftAnyons
