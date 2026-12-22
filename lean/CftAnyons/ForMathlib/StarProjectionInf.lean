/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Orthogonal projections onto a decreasing family of closed subspaces

The orthogonal projections onto a decreasing family of closed subspaces converge strongly to the
projection onto the intersection.
-/

@[expose] public section

open Filter Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- For a decreasing family of closed subspaces `K i`, the orthogonal projection of `x` on `K i`
tends to the orthogonal projection of `x` on the intersection. -/
theorem Submodule.starProjection_tendsto_iInf {ι : Type*} [Preorder ι] (K : ι → Submodule 𝕜 E)
    [∀ i, (K i).HasOrthogonalProjection] [(⨅ i, K i).HasOrthogonalProjection] (hK : Antitone K)
    (x : E) :
    Tendsto (fun i ↦ (K i).starProjection x) atTop (𝓝 ((⨅ i, K i).starProjection x)) := by
  have h := starProjection_tendsto_closure_iSup (fun i ↦ (K i)ᗮ)
    (fun i j hij ↦ orthogonal_le (hK hij)) x
  have hcl : (⨆ i, (K i)ᗮ).topologicalClosure = (⨅ i, K i)ᗮ := by
    rw [← orthogonal_orthogonal_eq_closure, ← iInf_orthogonal]
    simp only [orthogonal_orthogonal]
  simp only [hcl] at h
  simpa [starProjection_orthogonal_val] using h.const_sub x
