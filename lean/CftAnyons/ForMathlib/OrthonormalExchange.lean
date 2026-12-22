/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # A unitary that exchanges two orthonormal families -/

@[expose] public section

open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Two orthonormal families that are orthogonal to each other are exchanged by a unitary that fixes
everything orthogonal to the differences. -/
theorem exists_exchange {κ : Type*} {v w : κ → E} (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w)
    (hvw : ∀ i j, ⟪v i, w j⟫_ℂ = 0) : ∃ G ∈ unitary (E →L[ℂ] E), star G = G ∧
      (∀ j, G (v j) = w j) ∧ (∀ j, G (w j) = v j) ∧
      ∀ z, (∀ j, ⟪v j - w j, z⟫_ℂ = 0) → G z = z := by
  classical
  let K := (Submodule.span ℂ (range fun j ↦ v j - w j)).topologicalClosure
  let T : E ≃ₗᵢ[ℂ] E := Kᗮ.reflection
  have hfix (z : E) (hz : ∀ j, ⟪v j - w j, z⟫_ℂ = 0) : T z = z := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hz j
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hneg (j : κ) : T (v j - w j) = -(v j - w j) := by
    refine Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg ?_
    exact Submodule.le_topologicalClosure (Submodule.span ℂ (range fun j ↦ v j - w j))
      (Submodule.subset_span (mem_range_self j))
  have hpos (j : κ) : T (v j + w j) = v j + w j := hfix _ fun i ↦ by
    have := inner_eq_zero_symm.1 (hvw j i)
    rw [inner_sub_left, inner_add_right, inner_add_right, hvw, this,
      orthonormal_iff_ite.1 hv, orthonormal_iff_ite.1 hw]
    simp
  have hT (z : E) : T (T z) = z := Submodule.reflection_reflection _ z
  have hvj (j : κ) : T (v j) = w j := by
    have h₁ : (2 : ℂ) • v j = (v j - w j) + (v j + w j) := by rw [two_smul]; abel
    have h₂ : (2 : ℂ) • w j = -(v j - w j) + (v j + w j) := by rw [two_smul]; abel
    have : (2 : ℂ) • T (v j) = (2 : ℂ) • w j := by
      rw [← map_smul, h₁, map_add, hneg, hpos, h₂]
    exact smul_right_injective E two_ne_zero this
  let G : unitary (E →L[ℂ] E) := Unitary.linearIsometryEquiv.symm T
  have hs : star G = G := by
    rw [Unitary.star_eq_inv, inv_eq_iff_mul_eq_one]
    exact Subtype.ext (ContinuousLinearMap.ext hT)
  exact ⟨G, G.2, congrArg Subtype.val hs, hvj, fun j ↦ by
    have := hT (v j); rw [hvj] at this; exact this, hfix⟩

end CftAnyons
