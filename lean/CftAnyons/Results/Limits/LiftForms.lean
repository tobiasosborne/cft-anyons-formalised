/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StageComparison

/-!
# Forms of operators on lifted vectors

Convergence of embedded stage vectors gives convergence of their inner products. Applied
to the lifts of a common domain, this gives the limiting adjoint relation and convergence
of the forms of products of two stage operators.
-/

@[expose] public section

open Filter
open scoped InnerProduct InnerProductSpace Topology

namespace CftAnyons.StageEmbedding

variable {ι : Type*} {l : Filter ι} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {𝓗 : Type*} [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℂ 𝓗] (S : StageEmbedding l H 𝓗) (Λ : S.Lifts)

/-- The norms of lifted vectors converge to their limit-space norms. `module: lift-forms.norm` -/
theorem tendsto_norm_lift (ξ : Λ.dom) : Tendsto (fun i ↦ ‖Λ.lift i ξ‖) l (𝓝 ‖(ξ : 𝓗)‖) := by
  simpa only [LinearIsometry.norm_map] using (S.tendsto_J_lift Λ ξ).norm

/-- The comparison and lift agree in norm in the limit. `module: lift-forms.adjoint_lift` -/
theorem tendsto_comparison_sub_lift (η : Λ.dom) :
    Tendsto (fun i ↦ ‖S.Λ i η - Λ.lift i η‖) l (𝓝 0) := by
  simpa only [norm_sub_rev] using Λ.tendsto_norm_sub η

private theorem tendsto_inner_of_tendsto_J {x y : ∀ i, H i} {x₀ y₀ : 𝓗}
    (hx : Tendsto (fun i ↦ S.J i (x i)) l (𝓝 x₀))
    (hy : Tendsto (fun i ↦ S.J i (y i)) l (𝓝 y₀)) :
    Tendsto (fun i ↦ ⟪x i, y i⟫_ℂ) l (𝓝 ⟪x₀, y₀⟫_ℂ) := by
  simpa only [LinearIsometry.inner_map_map] using hx.inner (𝕜 := ℂ) hy

/-- Strong convergence on lifts implies convergence of the corresponding forms.
`module: lift-forms.inner` -/
theorem tendsto_inner_lift (A : ∀ i, H i →L[ℂ] H i) (A₀ : Λ.dom →ₗ[ℂ] 𝓗)
    (hA : ∀ ξ, Tendsto (fun i ↦ S.J i (A i (Λ.lift i ξ))) l (𝓝 (A₀ ξ)))
    (η ξ : Λ.dom) :
    Tendsto (fun i ↦ ⟪Λ.lift i η, A i (Λ.lift i ξ)⟫_ℂ) l (𝓝 ⟪(η : 𝓗), A₀ ξ⟫_ℂ) :=
  S.tendsto_inner_of_tendsto_J (S.tendsto_J_lift Λ η) (hA ξ)

variable [∀ i, CompleteSpace (H i)]

/-- Strong convergence on lifts for an operator and its adjoint yields the adjoint
identity on the limiting domain. `module: lift-forms.adjoint` -/
theorem inner_adjoint_eq_of_tendsto [l.NeBot] (A : ∀ i, H i →L[ℂ] H i)
    (A₀ A₁ : Λ.dom →ₗ[ℂ] 𝓗)
    (hA : ∀ ξ, Tendsto (fun i ↦ S.J i (A i (Λ.lift i ξ))) l (𝓝 (A₀ ξ)))
    (hA' : ∀ ξ, Tendsto (fun i ↦ S.J i (((A i)†) (Λ.lift i ξ))) l (𝓝 (A₁ ξ)))
    (η ξ : Λ.dom) : ⟪A₁ η, (ξ : 𝓗)⟫_ℂ = ⟪(η : 𝓗), A₀ ξ⟫_ℂ := by
  have h : Tendsto (fun i ↦ ⟪Λ.lift i η, A i (Λ.lift i ξ)⟫_ℂ) l (𝓝 ⟪A₁ η, (ξ : 𝓗)⟫_ℂ) := by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using
      S.tendsto_inner_of_tendsto_J (hA' η) (S.tendsto_J_lift Λ ξ)
  exact tendsto_nhds_unique h (S.tendsto_inner_lift Λ A A₀ hA η ξ)

/-- The forms of products converge by moving the left factor to the first argument.
`module: lift-forms.product` -/
theorem tendsto_inner_lift_mul (A B : ∀ i, H i →L[ℂ] H i) (A₁ B₀ : Λ.dom →ₗ[ℂ] 𝓗)
    (hA' : ∀ η, Tendsto (fun i ↦ S.J i (((A i)†) (Λ.lift i η))) l (𝓝 (A₁ η)))
    (hB : ∀ ξ, Tendsto (fun i ↦ S.J i (B i (Λ.lift i ξ))) l (𝓝 (B₀ ξ)))
    (η ξ : Λ.dom) :
    Tendsto (fun i ↦ ⟪Λ.lift i η, (A i * B i) (Λ.lift i ξ)⟫_ℂ) l (𝓝 ⟪A₁ η, B₀ ξ⟫_ℂ) := by
  simpa only [ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp] using
    S.tendsto_inner_of_tendsto_J (hA' η) (hB ξ)

end CftAnyons.StageEmbedding
