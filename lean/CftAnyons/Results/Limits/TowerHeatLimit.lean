/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.StageComparison
public import CftAnyons.Results.Limits.VectorHeatLimit
public import CftAnyons.Results.Limits.VectorLimit

/-!
# Heat limits from stage towers

Let `T` be a stage tower with finite-dimensional stages `K k` and limit space `𝓗`, embedded
compatibly into a Hilbert space `G` by isometries `j k`. If injective positive contractions `X k`
on the stages follow the comparison maps, in the sense that `X k - Λ k X₀ (Λ k)†` tends to `0` in
extended trace norm for an injective positive contraction `X₀` of finite extended trace norm, then
they form a heat limit. Its limit embedding is the strong limit of `j k ∘ Λ k`.

## Main results

* `CftAnyons.StageTower.exists_heatLimit`: the heat limit of a stage tower.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace CftAnyons

local instance instCompleteSpaceTowerHeatLimit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H

/-- Injective positive contractions on the finite-dimensional stages of a stage tower that follow
its comparison maps form a heat limit, whose limit embedding is the strong limit of the embedded
comparison maps. `module: tower-heat-limit.tower` -/
theorem StageTower.exists_heatLimit {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)]
    {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    (T : StageTower K 𝓗) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ)
    (X : ∀ k, K k →L[ℂ] K k) (hX0 : ∀ k, 0 ≤ X k) (hX1 : ∀ k, X k ≤ 1)
    (hXinj : ∀ k, Function.Injective (X k))
    (X₀ : 𝓗 →L[ℂ] 𝓗) (h0 : 0 ≤ X₀) (h1 : X₀ ≤ 1) (hinj : Function.Injective X₀)
    (hT : extendedTraceNorm X₀ ≠ ⊤)
    (hX : Tendsto (fun k ↦ extendedTraceNorm (X k - T.Λ k ∘L X₀ ∘L (T.Λ k)†)) atTop (𝓝 0)) :
    ∃ P : HeatLimit atTop K G 𝓗, P.heat = X ∧ P.limitHeat = X₀ ∧ P.emb = j ∧
      ∀ ξ, Tendsto (fun k ↦ j k (T.Λ k ξ)) atTop (𝓝 (P.limitEmb ξ)) := by
  obtain ⟨J, hJ, -⟩ := T.exists_isometry_tendsto j hj
  obtain ⟨P, hheat, hlimit, hemb, rfl⟩ := exists_heatLimit_of_comparison j J T.Λ T.norm_le_one hJ
    X hX0 hX1 hXinj X₀ h0 h1 hinj hT hX
  exact ⟨P, hheat, hlimit, hemb, hJ⟩

end CftAnyons
