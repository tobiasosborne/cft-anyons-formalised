/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Time resolutions

Widths `η k` such that the averages of the stage evolutions over times of order `η k` converge
strongly to the projection onto the physical space.
-/

@[expose] public section

open ContinuousLinearMap Filter MeasureTheory Topology
open NormedSpace (exp)

namespace CftAnyons

/-- The widths `η k` resolve the physical space `J H`: the averages of the time evolutions with the
weight `f` squeezed to width `η k`, and those with the conjugate weight, converge strongly to its
projection. The conjugate weight serves the adjoints of averaged observables. Meant for integrable
`f` of integral one and `η k > 0`; every theorem states these hypotheses.
`db: time-resolution-family` -/
def IsTimeResolution {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] [∀ k, CompleteSpace (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : ∀ k, K k →L[ℂ] K k) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (J : H →ₗᵢ[ℂ] G) (f : ℝ → ℂ) (η : ℕ → ℝ) : Prop :=
  ∀ g ∈ ({f, fun t ↦ starRingEnd ℂ (f t)} : Set (ℝ → ℂ)), ∀ ζ : G,
    Tendsto (fun k ↦ j k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
      exp (((t : ℂ) * Complex.I) • B k) (adjoint (j k).toContinuousLinearMap ζ))) atTop
      (𝓝 (J (adjoint J.toContinuousLinearMap ζ)))

end CftAnyons
