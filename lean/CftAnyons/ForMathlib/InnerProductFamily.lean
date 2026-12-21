/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Isometries determined by inner products on spanning families -/

@[expose] public section

open scoped InnerProductSpace

/-- A map from a family of dense span to a family with the same pairwise inner products extends
to a linear isometry into the complete target. -/
theorem exists_linearIsometry_of_inner_eq {𝕜 ι E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (v : ι → E) (w : ι → F) (hv : Dense (Submodule.span 𝕜 (Set.range v) : Set E))
    (h : ∀ i j, ⟪w i, w j⟫_𝕜 = ⟪v i, v j⟫_𝕜) :
    ∃ f : E →ₗᵢ[𝕜] F, ∀ i, f (v i) = w i := by
  let e := Finsupp.linearCombination 𝕜 v
  let g := Finsupp.linearCombination 𝕜 w
  have he : DenseRange e := by
    change Dense (LinearMap.range e : Set E)
    rw [Finsupp.range_linearCombination]
    exact hv
  have hg (x : ι →₀ 𝕜) : ‖g x‖ = ‖e x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜) (e x)]
    simp only [e, g, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  refine ⟨g.extendOfIsometry he hg, fun i ↦ ?_⟩
  have hi := g.extendOfIsometry_eq he hg (Finsupp.single i 1)
  simpa [e, g] using hi
