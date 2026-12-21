/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FiniteRankStrongConvergence

/-! # Strong convergence is uniform on a finite-rank input

Module `uniform-subspace-cutoff`.
-/

@[expose] public section

namespace CftAnyons

open Filter
open scoped Topology

/-- `module: uniform-subspace-cutoff.uniform` -/
theorem tendsto_norm_sub_comp_of_finiteDimensional_range {H 𝒟 𝒟' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [NormedAddCommGroup 𝒟']
    [InnerProductSpace ℂ 𝒟'] {ι : Type*} {l : Filter ι} (B : ι → 𝒟 →L[ℂ] 𝒟') (B₀ : 𝒟 →L[ℂ] 𝒟') (hB
    : ∀ ψ, Tendsto (fun i ↦ B i ψ) l (𝓝 (B₀ ψ))) (F : H →L[ℂ] 𝒟) [FiniteDimensional ℂ
    (LinearMap.range F.toLinearMap)] : Tendsto (fun i ↦ ‖(B i - B₀) ∘L F‖) l (𝓝 0) :=
  ContinuousLinearMap.tendsto_norm_sub_comp_of_finiteDimensional_range B B₀ hB F

/-- `module: uniform-subspace-cutoff.cutoff` -/
theorem exists_norm_one_sub_comp_le {H 𝒟 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] (Q : ℕ → 𝒟 →L[ℂ] 𝒟) (hQ : ∀ ψ, Tendsto (fun m ↦
    Q m ψ) atTop (𝓝 ψ)) (F : H →L[ℂ] 𝒟) [FiniteDimensional ℂ (LinearMap.range F.toLinearMap)] (ε :
    ℝ) (hε : 0 < ε) : ∃ m, ‖(1 - Q m) ∘L F‖ ≤ ε := by
  have h := tendsto_norm_sub_comp_of_finiteDimensional_range Q 1 hQ F
  obtain ⟨m, hm⟩ := (h.eventually_lt_const hε).exists
  have heq : (1 - Q m) ∘L F = -((Q m - 1) ∘L F) := by
    rw [← ContinuousLinearMap.neg_comp, neg_sub]
  refine ⟨m, ?_⟩
  rw [heq, norm_neg]
  exact hm.le

end CftAnyons
