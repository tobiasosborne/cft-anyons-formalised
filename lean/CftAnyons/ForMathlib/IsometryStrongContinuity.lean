/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! # Strong continuity of families of isometries

A family of linear isometries is strongly continuous if it is so on a dense set of vectors. A family
of linear isometric equivalences is strongly continuous if the family of the inverses is. -/

@[expose] public section

open Filter Topology

variable {S 𝕜 E F : Type*} [TopologicalSpace S] [Semiring 𝕜]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module 𝕜 E] [Module 𝕜 F]

/-- A family of linear isometries that is continuous on each vector of a dense set is continuous on
every vector. -/
theorem LinearIsometry.continuous_apply_of_dense {U : S → E →ₗᵢ[𝕜] F} {D : Set E} (hD : Dense D)
    (h : ∀ x ∈ D, Continuous fun s ↦ U s x) (x : E) : Continuous fun s ↦ U s x := by
  refine continuous_of_uniform_approx_of_continuous fun V hV ↦ ?_
  obtain ⟨ε, hε, hV⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨y, hy, hxy⟩ := hD.exists_dist_lt x hε
  exact ⟨_, h y hy, fun s ↦ hV (by rwa [(U s).dist_map])⟩

/-- A family of isometric equivalences that is continuous on each vector of a dense set is
continuous on every vector. -/
theorem LinearIsometryEquiv.continuous_apply_of_dense {U : S → E ≃ₗᵢ[𝕜] F} {D : Set E}
    (hD : Dense D) (h : ∀ x ∈ D, Continuous fun s ↦ U s x) (x : E) :
    Continuous fun s ↦ U s x :=
  LinearIsometry.continuous_apply_of_dense (U := fun s ↦ (U s).toLinearIsometry) hD h x

/-- A family of isometric equivalences is strongly continuous if the inverses are. -/
theorem LinearIsometryEquiv.continuous_apply_of_symm {U : S → E ≃ₗᵢ[𝕜] F}
    (h : ∀ y, Continuous fun s ↦ (U s).symm y) (x : E) : Continuous fun s ↦ U s x := by
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ tendsto_iff_dist_tendsto_zero.mpr ?_
  have h₀ := ((h (U s₀ x)).tendsto s₀).dist (tendsto_const_nhds (x := x))
  rw [symm_apply_apply, dist_self] at h₀
  refine h₀.congr fun s ↦ ?_
  rw [← (U s).dist_map, apply_symm_apply, dist_comm]
