/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter

/-! # The finite spectral multiplier -/

@[expose] public section

open scoped InnerProduct InnerProductSpace ComplexConjugate
open ContinuousLinearMap Module

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- The multiplier of a pair of finite-dimensional operators by a function of the level difference.

`db: spectral-multiplier` -/
noncomputable def spectralMultiplier {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K']
    (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ : ℝ → ℂ)
    (X : K' →L[ℂ] K) : K' →L[ℂ] K :=
  ∑ᶠ (a : ℝ) (b : ℝ), φ (a - b) • (cfc (fun x : ℝ ↦ if x = a then (1 : ℝ) else 0) D ∘L X ∘L
    cfc (fun x : ℝ ↦ if x = b then (1 : ℝ) else 0) D')

end CftAnyons
