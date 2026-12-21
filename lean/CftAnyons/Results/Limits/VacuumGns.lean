/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.GroundVectorLimit
public import CftAnyons.Results.Limits.ObservableLimit

/-! # The vacuum state of the limit representation -/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

namespace CftAnyons.HeatLimit

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- Vacuum expectations of a carried observable converge to its limit vacuum expectation.
`module: vacuum-gns.state` -/
theorem tendsto_vacuum_state
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {T : StageTower K 𝓗} (O : T.Observables) (P : HeatLimit atTop K G 𝓗)
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσ : ∀ k a (ψ : K k), σ k a (P.emb k ψ) = P.emb k (O.π k a ψ))
    (hσα : ∀ k a, σ (k + 1) (O.α k a) = σ k a)
    (ν : ℝ) (hν : P.limitHeat ≤ ν • (1 : 𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗) (hΩ : ‖Ω‖ = 1)
    (hX : P.limitHeat Ω = (ν : ℂ) • Ω)
    (hsimple : ∀ ξ, P.limitHeat ξ = (ν : ℂ) • ξ → ∃ c : ℂ, ξ = c • Ω)
    (ω : ∀ k, K k) (hω : ∀ k, ‖ω k‖ = 1) (μ : ℕ → ℝ)
    (hμ : ∀ k, P.heat k ≤ μ k • (1 : K k →L[ℂ] K k))
    (hev : ∀ k, P.heat k (ω k) = (μ k : ℂ) • ω k)
    (m : ℕ) (x : ∀ k, O.𝔄 k) (hx : ∀ k, m ≤ k → x (k + 1) = O.α k (x k)) :
    Tendsto (fun k ↦ ⟪ω k, O.π k (x k) (ω k)⟫_ℂ) atTop
      (𝓝 ⟪P.limitEmb Ω, σ m (x m) (P.limitEmb Ω)⟫_ℂ) := by
  have he (k : ℕ) (hk : m ≤ k) : σ k (x k) = σ m (x m) := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hx k hk, hσα, ih]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h := P.tendsto_ground_expectation ν hν Ω hΩ hX hsimple ω hω μ hμ hev
    ‖σ m (x m)‖ ε hε
  filter_upwards [h, eventually_ge_atTop m] with k hk hkm
  rw [dist_eq_norm, ← (P.emb k).inner_map_map, ← hσ, he k hkm]
  exact hk _ le_rfl

/-- The embedded unit vacuum has dense orbit under the represented stage algebras.
`module: vacuum-gns.cyclic` -/
theorem dense_vacuum_orbit
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {T : StageTower K 𝓗} (O : T.Observables) (P : HeatLimit atTop K G 𝓗)
    (hj : ∀ k (ψ : K k), P.emb (k + 1) (T.V k ψ) = P.emb k ψ)
    (hdense : Dense (⋃ k, Set.range (P.emb k))) (hsurj : ∀ k, Function.Surjective (O.π k))
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσ : ∀ k a (ψ : K k), σ k a (P.emb k ψ) = P.emb k (O.π k a ψ))
    (hσα : ∀ k a, σ (k + 1) (O.α k a) = σ k a) (Ω : 𝓗) (hΩ : ‖Ω‖ = 1) :
    Dense (⋃ k, Set.range fun a : O.𝔄 k ↦ σ k a (P.limitEmb Ω)) := by
  apply O.dense_limitRep_orbit P.emb hj hdense hsurj σ hσ hσα
  exact norm_ne_zero_iff.mp (by rw [P.limitEmb.norm_map, hΩ]; exact one_ne_zero)

end CftAnyons.HeatLimit
