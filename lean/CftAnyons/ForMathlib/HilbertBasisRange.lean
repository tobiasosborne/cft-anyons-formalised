/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HilbertBasisSum

/-! # The part of a Hilbert basis in the range of an isometry -/

@[expose] public section

open Submodule

/-- If every vector of a Hilbert basis lies in the range of an isometry `j` or is orthogonal to it,
then the preimages of those in the range are a Hilbert basis of the domain of `j`. -/
theorem HilbertBasis.exists_of_mem_range_or_orthogonal {κ F H : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis κ ℂ F) (j : H →ₗᵢ[ℂ] F) {p : κ → Prop}
    (hb : ∀ k, (p k → b k ∈ Set.range j) ∧ (¬ p k → b k ∈ (LinearMap.range j.toLinearMap)ᗮ)) :
    ∃ a : HilbertBasis {k // p k} ℂ H, ∀ k, j (a k) = b k := by
  choose v hv using fun k : {k // p k} ↦ (hb k).1 k.2
  have ho : Orthonormal ℂ v := by
    rw [← j.orthonormal_comp_iff]
    exact (funext hv : j ∘ v = _) ▸ b.orthonormal.comp _ Subtype.val_injective
  obtain ⟨a, ha⟩ := ho.exists_hilbertBasis fun x hx ↦ by
    refine j.injective ((b.eq_zero_of_inner_eq_zero fun k ↦ ?_).trans (map_zero j).symm)
    by_cases hk : p k
    · rw [← hv ⟨k, hk⟩, j.inner_map_map, hx]
    · exact inner_left_of_mem_orthogonal (LinearMap.mem_range_self j.toLinearMap x) ((hb k).2 hk)
  exact ⟨a, fun k ↦ ha ▸ hv k⟩
