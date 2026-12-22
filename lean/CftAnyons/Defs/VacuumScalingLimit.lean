/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.LocalTower
public import CftAnyons.Defs.StageComparison
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Vacuum scaling limits

A local observable tower with a Hamiltonian at every stage has a net on the circle with its heat as
vacuum scaling limit if the stages, their observables, both heats and the algebras of the eventual
supports converge to those of the net on one Hilbert space. Real times, products, averages, the
vacuum and rotations are theorems about every vacuum scaling limit and not part of the definition.
-/

@[expose] public section

open ContinuousLinearMap Filter Topology
open NormedSpace (exp)

namespace CftAnyons

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  [∀ k, CompleteSpace (K k)]
  {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vacuum scaling limit of L94 §1. The space `G` with `j k` is the Hilbert direct limit of the
stage spaces, `σ` the representation of the observable limit and `J` the limit of the comparisons.
With `h k` the Hamiltonian of stage `k` and `X` the heat of the net `A` at time one, both heats
converge at every positive time, and the algebras of the eventual supports compress to the net. The
Hamiltonians are not shifted, and `J` need not be onto. `db: vacuum-scaling-limit` -/
structure IsVacuumScalingLimit {S : StageTower K H} {O : S.Observables} (L : O.Local)
    (h : ∀ k, O.𝔄 k) (A : CircleNet H) (X : H →L[ℂ] H) (j : ∀ k, K k →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)) : Prop where
  /-- The inclusions are compatible with the stage isometries. -/
  emb_step : ∀ k ψ, j (k + 1) (S.V k ψ) = j k ψ
  /-- Their ranges have dense union. -/
  dense_emb : Dense (⋃ k, Set.range (j k))
  /-- `J` is the strong limit of the comparisons. -/
  tendsto_emb : ∀ ξ, Tendsto (fun k ↦ j k (S.Λ k ξ)) atTop (𝓝 (J ξ))
  /-- The representation acts at every stage as the stage representation. -/
  rep_emb : ∀ k a ψ, σ k a (j k ψ) = j k (O.π k a ψ)
  /-- It is a representation of the observable limit. -/
  rep_step : ∀ k a, σ (k + 1) (O.α k a) = σ k a
  /-- The heats of the rings converge in trace norm. -/
  tendsto_heat : ∀ t : ℝ, 0 < t → Tendsto (fun k ↦ extendedTraceNorm
    ((j k).toContinuousLinearMap ∘L exp ((-t : ℂ) • O.π k (h k)) ∘L
        adjoint (j k).toContinuousLinearMap -
      J.toContinuousLinearMap ∘L (X ^ t) ∘L adjoint J.toContinuousLinearMap)) atTop (𝓝 0)
  /-- The represented heats of the full stage families converge strongly. -/
  tendsto_rep_heat : ∀ t : ℝ, 0 < t → ∀ ζ, Tendsto (fun k ↦ σ k (exp ((-t : ℂ) • h k)) ζ) atTop
    (𝓝 (J ((X ^ t) (adjoint J.toContinuousLinearMap ζ))))
  /-- The algebras of the eventual inner supports compress to the net. -/
  compress : ∀ I, (fun Z ↦ adjoint J.toContinuousLinearMap ∘L Z ∘L J.toContinuousLinearMap) ''
    (L.eventualSupport σ I : Set (G →L[ℂ] G)) = A.algebras I
  /-- So do their elements that commute with the projection to the physical space. -/
  compress_reducing : ∀ I,
    (fun Z ↦ adjoint J.toContinuousLinearMap ∘L Z ∘L J.toContinuousLinearMap) ''
    ((L.eventualSupport σ I : Set (G →L[ℂ] G)) ∩
      Set.centralizer {J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap}) = A.algebras I

end CftAnyons
