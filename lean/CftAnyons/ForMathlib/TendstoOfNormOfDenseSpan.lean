/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous
import CftAnyons.ForMathlib.StrongConvergenceSpan
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Weak convergence and convergence of the norms

In an inner product space a family converges to `u` if its norms converge to the norm of `u` and its
inner products with the vectors of a set of dense span converge to those of `u`.
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

/-- If the norms of `w i` converge to the norm of `u`, and the inner products of `w i` with the
vectors of a set of dense span converge to those of `u`, then `w i` converges to `u`. -/
theorem tendsto_of_tendsto_norm_of_dense_span {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {l : Filter ι} {w : ι → E} {u : E} {s : Set E}
    (hs : Dense (Submodule.span 𝕜 s : Set E)) (hnorm : Tendsto (fun i ↦ ‖w i‖) l (𝓝 ‖u‖))
    (h : ∀ y ∈ s, Tendsto (fun i ↦ ⟪w i, y⟫_𝕜) l (𝓝 ⟪u, y⟫_𝕜)) : Tendsto w l (𝓝 u) := by
  have hbound : ∀ᶠ i in l, ‖innerSL 𝕜 (w i) - innerSL 𝕜 u‖ ≤ ‖u‖ + 1 + ‖u‖ := by
    filter_upwards [hnorm.eventually_le_const (lt_add_one ‖u‖)] with i hi
    rw [← map_sub, innerSL_apply_norm]
    exact (norm_sub_le _ _).trans (by gcongr)
  have hu : Tendsto (fun i ↦ ⟪w i, u⟫_𝕜) l (𝓝 ⟪u, u⟫_𝕜) :=
    ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span hs (by positivity) hbound h u
  have hre : Tendsto (fun i ↦ RCLike.re ⟪w i, u⟫_𝕜) l (𝓝 (‖u‖ ^ 2)) := by
    simpa only [inner_self_eq_norm_sq, Function.comp_def] using
      (RCLike.continuous_re.tendsto _).comp hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun i ↦ ‖w i - u‖ ^ 2) l (𝓝 0) := by
    simp only [norm_sub_sq (𝕜 := 𝕜)]
    convert ((hnorm.pow 2).sub (hre.const_mul 2)).add_const (‖u‖ ^ 2) using 2
    ring
  simpa using hsq.sqrt
