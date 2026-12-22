/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.StageComparison
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Irreducible scaling limits of one sector

An observable tower with a Hamiltonian at every stage has an operator `X` as heat of its scaling
limit if the stages, their observables and both heats converge on one Hilbert space, on which the
limit observables act irreducibly. This is the vacuum scaling limit without the net, and no vector
fixed by `X` is assumed. Real times and rotations are theorems about every such limit and not part
of the definition.
-/

@[expose] public section

open ContinuousLinearMap Filter Topology
open NormedSpace (exp)

namespace CftAnyons

/-- The irreducible scaling limit of one sector. The space `G` with `j k` is the Hilbert direct
limit of the stage spaces, `σ` the representation of the observable limit, which is irreducible, and
`J` the limit of the comparisons. With `h k` the Hamiltonian of stage `k` and `X` the heat of the
sector at time one, both heats converge at every positive time. The Hamiltonians are not shifted,
and `J` need not be onto. `db: sector-scaling-limit` -/
structure IsSectorScalingLimit {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] [∀ k, CompleteSpace (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StageTower K H} {O : S.Observables}
    (h : ∀ k, O.𝔄 k) (X : H →L[ℂ] H) (j : ∀ k, K k →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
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
  /-- Only scalars commute with all represented observables. -/
  irreducible : ∀ T : G →L[ℂ] G, (∀ k a, Commute T (σ k a)) → ∃ c : ℂ, T = c • 1
  /-- The heats of the stages converge in trace norm. -/
  tendsto_heat : ∀ t : ℝ, 0 < t → Tendsto (fun k ↦ extendedTraceNorm
    ((j k).toContinuousLinearMap ∘L exp ((-t : ℂ) • O.π k (h k)) ∘L
        adjoint (j k).toContinuousLinearMap -
      J.toContinuousLinearMap ∘L (X ^ t) ∘L adjoint J.toContinuousLinearMap)) atTop (𝓝 0)
  /-- The represented heats of the full stage families converge strongly. -/
  tendsto_rep_heat : ∀ t : ℝ, 0 < t → ∀ ζ, Tendsto (fun k ↦ σ k (exp ((-t : ℂ) • h k)) ζ) atTop
    (𝓝 (J ((X ^ t) (adjoint J.toContinuousLinearMap ζ))))

end CftAnyons
