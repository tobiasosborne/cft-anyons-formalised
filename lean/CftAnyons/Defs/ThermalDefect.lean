/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TimeTranslate
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The thermal defect of a probe -/

@[expose] public section

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The thermal defect of the probe `B` for the heat `X` at time scale `δ`: the mean over
`t ∈ [-δ, δ]` of the real part of the trace of `X (B_t - B)† (B_t - B)`, where `B_t` is the
time translate of `B` by `t`. `db: thermal-defect` -/
noncomputable def thermalDefect (X : K →L[ℂ] K) (δ : ℝ) (B : K →L[ℂ] K) : ℝ :=
  (2 * δ)⁻¹ * ∫ t in (-δ)..δ,
    (LinearMap.trace ℂ K ((X ∘L
        ContinuousLinearMap.adjoint (timeTranslate X t B - B) ∘L
          (timeTranslate X t B - B) :
        K →L[ℂ] K) : K →ₗ[ℂ] K)).re

end CftAnyons
