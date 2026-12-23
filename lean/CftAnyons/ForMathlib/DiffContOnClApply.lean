/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Strongly differentiable families of operators applied to a differentiable vector

A bounded family `A` of operators whose orbits `z ↦ A z ξ` are differentiable need not be
differentiable in norm. Applied to a differentiable vector `u z` it is still differentiable, so
products of such families are again of this kind.

## Main results

* `ContinuousLinearMap.tendsto_apply_of_norm_le`: the strong limit applied to a convergent vector.
* `ContinuousLinearMap.hasDerivAt_apply_of_norm_le`: the product rule.
* `DiffContOnCl.clm_comp_apply`: the family `z ↦ A (φ z) (u z)`.
-/

public section

open Filter Set Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace ContinuousLinearMap

/-- If the operators `A i` are bounded by `C` and converge on the limit `v` of the vectors `u i`,
then `A i (u i)` converges to the same limit. -/
theorem tendsto_apply_of_norm_le {ι : Type*} {l : Filter ι} {A : ι → E →L[𝕜] F} {u : ι → E} {v : E}
    {w : F} {C : ℝ} (hC : ∀ᶠ i in l, ‖A i‖ ≤ C) (hu : Tendsto u l (𝓝 v))
    (hA : Tendsto (fun i ↦ A i v) l (𝓝 w)) : Tendsto (fun i ↦ A i (u i)) l (𝓝 w) := by
  have h0 : Tendsto (fun i ↦ C * ‖u i - v‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul C
  have h1 : Tendsto (fun i ↦ A i (u i - v)) l (𝓝 0) :=
    squeeze_zero_norm' (hC.mono fun i hi ↦ (A i).le_of_opNorm_le hi _) h0
  simpa using h1.add hA

/-- The product rule for a bounded family of operators `A` that is differentiable on the vector
`u z` and strongly continuous at `z`. -/
theorem hasDerivAt_apply_of_norm_le {A : 𝕜 → E →L[𝕜] F} {u : 𝕜 → E} {z : 𝕜} {u' : E} {v : F}
    {C : ℝ} (hC : ∀ᶠ w in 𝓝 z, ‖A w‖ ≤ C) (hc : ∀ ξ, ContinuousAt (fun w ↦ A w ξ) z)
    (hA : HasDerivAt (fun w ↦ A w (u z)) v z) (hu : HasDerivAt u u' z) :
    HasDerivAt (fun w ↦ A w (u w)) (A z u' + v) z := by
  have h : HasDerivAt (fun w ↦ A w (u w - u z)) (A z u') z := by
    rw [hasDerivAt_iff_tendsto_slope] at hu ⊢
    refine (tendsto_apply_of_norm_le (hC.filter_mono nhdsWithin_le_nhds) hu
      ((hc u').tendsto.mono_left nhdsWithin_le_nhds)).congr fun w ↦ ?_
    simp [slope_def_module]
  exact (h.add hA).congr_deriv rfl |>.congr_of_eventuallyEq (.of_forall fun w ↦ by simp)

end ContinuousLinearMap

/-- Let the operators `A z` be bounded by `C` on the closure of `s`, and let their
orbits be differentiable on `s` and continuous on its closure. Let `φ` map the open set `t` into
`s`. If `φ` and `u` are differentiable on `t` and continuous on its closure, then so is
`z ↦ A (φ z) (u z)`. -/
theorem DiffContOnCl.clm_comp_apply {A : 𝕜 → E →L[𝕜] F} {φ : 𝕜 → 𝕜} {u : 𝕜 → E} {s t : Set 𝕜}
    {C : ℝ} (hA : ∀ ξ, DiffContOnCl 𝕜 (fun z ↦ A z ξ) s) (hC : ∀ z ∈ closure s, ‖A z‖ ≤ C)
    (hφ : DiffContOnCl 𝕜 φ t) (hm : MapsTo φ t s) (hu : DiffContOnCl 𝕜 u t) (ht : IsOpen t) :
    DiffContOnCl 𝕜 (fun z ↦ A (φ z) (u z)) t := by
  have hAφ (ξ : E) : DiffContOnCl 𝕜 (fun z ↦ A (φ z) ξ) t := (hA ξ).comp hφ hm
  have hCφ (z : 𝕜) (hz : z ∈ closure t) : ‖A (φ z)‖ ≤ C :=
    hC _ (hm.closure_of_continuousOn hφ.continuousOn hz)
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz' := ht.mem_nhds hz
    exact (ContinuousLinearMap.hasDerivAt_apply_of_norm_le
      (eventually_of_mem hz' fun w hw ↦ hCφ w (subset_closure hw))
      (fun ξ ↦ ((hAφ ξ).differentiableAt ht hz).continuousAt)
      ((hAφ (u z)).differentiableAt ht hz).hasDerivAt
      (hu.differentiableAt ht hz).hasDerivAt).differentiableAt.differentiableWithinAt
  · exact ContinuousLinearMap.tendsto_apply_of_norm_le
      (eventually_of_mem self_mem_nhdsWithin hCφ) (hu.continuousOn z hz)
      ((hAφ (u z)).continuousOn z hz)
