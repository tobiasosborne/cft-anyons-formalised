/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HeatLimit
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.Cauchy

/-! # Full output convergence on a heat limit -/

@[expose] public section

open Filter
open scoped Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- Full output convergence, uniformly over the parameter type `Θ`: the families `B θ` and
their limits `b θ` are uniformly bounded, the pointwise ranges of `b` and of its adjoints
are totally bounded, and the embedded finite-stage outputs and adjoint outputs converge
along `l` to the embedded limit outputs, uniformly in `θ`. `db: full-output-convergence` -/
structure HeatLimit.FullOutput (P : HeatLimit l K G 𝓗) {Θ : Type*}
    (B : Θ → ∀ i, K i →L[ℂ] K i) (b : Θ → 𝓗 →L[ℂ] 𝓗) : Prop where
  /-- The families `B` and `b` are bounded by one constant. -/
  bound : ∃ M : ℝ, (∀ θ i, ‖B θ i‖ ≤ M) ∧ ∀ θ, ‖b θ‖ ≤ M
  /-- For every vector `ξ`, the outputs `b θ ξ` form a totally bounded set. -/
  totallyBounded : ∀ ξ : 𝓗, TotallyBounded (Set.range fun θ ↦ b θ ξ)
  /-- For every vector `ξ`, the adjoint outputs form a totally bounded set. -/
  totallyBounded_adjoint : ∀ ξ : 𝓗,
    TotallyBounded (Set.range fun θ ↦ ContinuousLinearMap.adjoint (b θ) ξ)
  /-- The embedded finite-stage outputs converge uniformly in `θ` to the embedded limits. -/
  tendsto : ∀ ξ : 𝓗, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ,
    ‖(P.emb i).toContinuousLinearMap (B θ i
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ))) -
      P.limitEmb.toContinuousLinearMap (b θ ξ)‖ < ε
  /-- The embedded adjoint outputs converge uniformly in `θ` to the embedded limits. -/
  tendsto_adjoint : ∀ ξ : 𝓗, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ,
    ‖(P.emb i).toContinuousLinearMap (ContinuousLinearMap.adjoint (B θ i)
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ))) -
      P.limitEmb.toContinuousLinearMap (ContinuousLinearMap.adjoint (b θ) ξ)‖ < ε

/-- For an empty parameter type, every pair of families is in full output convergence.
`db: full-output-convergence` -/
theorem HeatLimit.FullOutput.of_isEmpty {Θ : Type*} [IsEmpty Θ] (P : HeatLimit l K G 𝓗)
    (B : Θ → ∀ i, K i →L[ℂ] K i) (b : Θ → 𝓗 →L[ℂ] 𝓗) : P.FullOutput B b where
  bound := ⟨0, fun θ ↦ (IsEmpty.false θ).elim, fun θ ↦ (IsEmpty.false θ).elim⟩
  totallyBounded ξ := by rw [Set.range_eq_empty]; exact totallyBounded_empty
  totallyBounded_adjoint ξ := by rw [Set.range_eq_empty]; exact totallyBounded_empty
  tendsto _ _ _ := .of_forall fun _ θ ↦ (IsEmpty.false θ).elim
  tendsto_adjoint _ _ _ := .of_forall fun _ θ ↦ (IsEmpty.false θ).elim

end CftAnyons
