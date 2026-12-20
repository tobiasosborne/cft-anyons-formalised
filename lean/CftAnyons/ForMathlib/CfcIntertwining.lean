/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CfcFiniteSpectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The functional calculus of intertwined operators in finite dimension

If `D ∘L V = V ∘L S` for normal operators `D` and `S` on finite-dimensional spaces, then
`cfc f D ∘L V = V ∘L cfc f S` for every function `f`. Every function is continuous on a finite
spectrum, and one polynomial interpolates `f` on the spectra of both operators.
-/

@[expose] public section

open Polynomial

namespace ContinuousLinearMap

/-- Polynomials in intertwined operators are intertwined. -/
theorem aeval_comp_of_comp_eq {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {D : F →L[𝕜] F} {S : E →L[𝕜] E} {V : E →L[𝕜] F} (h : D ∘L V = V ∘L S) (q : 𝕜[X]) :
    aeval D q ∘L V = V ∘L aeval S q := by
  have hpow (n : ℕ) (x : E) : (D ^ n) (V x) = V ((S ^ n) x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      exact congrArg _ (DFunLike.congr_fun h x)
  ext x
  change aeval D q (V x) = V (aeval S q x)
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp [hq, hr]
  | monomial n b => simp [aeval_monomial, hpow]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {D : F →L[ℂ] F} {S : E →L[ℂ] E} {V : E →L[ℂ] F}

/-- In finite dimension, an intertwining relation between normal operators passes to all values of
the complex functional calculus. No continuity of `f` is needed. -/
theorem cfc_comp_of_comp_eq (hD : IsStarNormal D) (hS : IsStarNormal S) (h : D ∘L V = V ∘L S)
    (f : ℂ → ℂ) : cfc f D ∘L V = V ∘L cfc f S := by
  classical
  have hs := D.finite_spectrum.union S.finite_spectrum
  let q := Lagrange.interpolate hs.toFinset id f
  have hq {x : ℂ} (hx : x ∈ spectrum ℂ D ∪ spectrum ℂ S) : f x = q.eval x :=
    (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hs.mem_toFinset.2 hx)).symm
  rw [cfc_congr fun x hx ↦ hq (.inl hx), cfc_congr fun x hx ↦ hq (.inr hx),
    cfc_polynomial q D hD, cfc_polynomial q S hS, aeval_comp_of_comp_eq h]

/-- In finite dimension, an intertwining relation between self-adjoint operators passes to all
values of the real functional calculus. No continuity of `f` is needed. -/
theorem cfc_real_comp_of_comp_eq (hD : IsSelfAdjoint D) (hS : IsSelfAdjoint S)
    (h : D ∘L V = V ∘L S) (f : ℝ → ℝ) : cfc f D ∘L V = V ∘L cfc f S := by
  rw [cfc_real_eq_complex f hD, cfc_real_eq_complex f hS]
  exact cfc_comp_of_comp_eq hD.isStarNormal hS.isStarNormal h _

end ContinuousLinearMap
