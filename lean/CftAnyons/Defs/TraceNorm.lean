/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! # The finite-dimensional trace norm -/

@[expose] public section

namespace CftAnyons

local instance (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

/-- The trace of the positive square root of `X† X`. `db: trace-norm` -/
noncomputable def traceNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (X : H →L[ℂ] H) : ℝ :=
  (LinearMap.trace ℂ H ((CFC.abs X : H →L[ℂ] H) : H →ₗ[ℂ] H)).re

end CftAnyons
