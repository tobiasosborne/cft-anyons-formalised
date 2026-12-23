/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Holomorphy of products of vector-valued functions

A bounded, strongly holomorphic family of operators applied to a holomorphic vector is holomorphic.
The inner product of `h (-conj z)` with `u z` is holomorphic if `h` and `u` are.
-/

public section

open Filter Topology Asymptotics Set
open scoped InnerProductSpace ComplexConjugate

section Apply

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {A : 𝕜 → E →L[𝕜] F} {g : 𝕜 → E} {s : Set 𝕜} {C : ℝ}

/-- A bounded, strongly continuous family of operators applied to a continuous function. -/
theorem ContinuousOn.clm_apply_of_norm_le (hA : ∀ v, ContinuousOn (fun z ↦ A z v) s)
    (hC : ∀ z ∈ s, ‖A z‖ ≤ C) (hg : ContinuousOn g s) : ContinuousOn (fun z ↦ A z (g z)) s := by
  intro x hx
  have h0 : Tendsto (fun z ↦ A z (g z - g x)) (𝓝[s] x) (𝓝 0) := by
    have h1 : Tendsto (fun z ↦ C * ‖g z - g x‖) (𝓝[s] x) (𝓝 0) := by
      simpa using ((hg x hx).sub_const (g x)).norm.const_mul C
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with z hz using (A z).le_of_opNorm_le (hC z hz) _
  simpa [ContinuousWithinAt] using h0.add (hA (g x) x hx)

/-- A bounded, strongly differentiable family of operators applied to a differentiable function. -/
theorem DifferentiableOn.clm_apply_of_norm_le (hA : ∀ v, DifferentiableOn 𝕜 (fun z ↦ A z v) s)
    (hC : ∀ z ∈ s, ‖A z‖ ≤ C) (hg : DifferentiableOn 𝕜 g s) :
    DifferentiableOn 𝕜 (fun z ↦ A z (g z)) s := by
  intro x hx
  set g' := derivWithin g s x
  have h1 : HasDerivWithinAt (fun z ↦ A z (g z - g x - (z - x) • g')) 0 s x := by
    rw [hasDerivWithinAt_iff_isLittleO]
    have := hasDerivWithinAt_iff_isLittleO.mp (hg x hx).hasDerivWithinAt
    refine IsBigO.trans_isLittleO (IsBigO.of_bound C ?_) this
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using (A z).le_of_opNorm_le (hC z hz) (g z - g x - (z - x) • g')
  have h2 : DifferentiableWithinAt 𝕜 (fun z ↦ (z - x) • A z g') s x :=
    (differentiableWithinAt_id.sub_const x).smul (hA g' x hx)
  refine ((h1.differentiableWithinAt.add h2).add (hA (g x) x hx)).congr_of_eventuallyEq ?_ ?_
  · exact Eventually.of_forall fun z ↦ by simp
  · simp

/-- A bounded, strongly holomorphic family of operators applied to a holomorphic function, with
continuity up to the boundary. -/
theorem DiffContOnCl.clm_apply_of_norm_le (hA : ∀ v, DiffContOnCl 𝕜 (fun z ↦ A z v) s)
    (hC : ∀ z ∈ closure s, ‖A z‖ ≤ C) (hg : DiffContOnCl 𝕜 g s) :
    DiffContOnCl 𝕜 (fun z ↦ A z (g z)) s :=
  ⟨.clm_apply_of_norm_le (fun v ↦ (hA v).1) (fun z hz ↦ hC z (subset_closure hz)) hg.1,
    .clm_apply_of_norm_le (fun v ↦ (hA v).2) hC hg.2⟩

end Apply

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inner product of `h (-conj z)` with `u z` is holomorphic if `h` and `u` are. -/
theorem DiffContOnCl.inner_neg_conj {h u : ℂ → H} {s : Set ℂ} (hs : IsOpen s)
    (hsc : ∀ z ∈ s, -conj z ∈ s) (hh : DiffContOnCl ℂ h s) (hu : DiffContOnCl ℂ u s) :
    DiffContOnCl ℂ (fun z ↦ ⟪h (-conj z), u z⟫_ℂ) s := by
  have hr : Continuous fun z : ℂ ↦ -conj z := by fun_prop
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have h1 : DifferentiableAt ℂ (fun w ↦ h (-w)) (conj z) :=
      (hh.differentiableAt hs (hsc z hz)).comp (conj z) differentiableAt_id.neg
    have h2 : DifferentiableAt ℂ (fun w ↦ innerSL ℂ (h (-conj w))) z :=
      h1.comp_semilinear₂ (innerSL ℂ) (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
    exact (h2.clm_apply (hu.differentiableAt hs hz)).differentiableWithinAt
  · exact (hh.2.comp hr.continuousOn (MapsTo.closure hsc hr)).inner hu.2
