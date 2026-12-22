/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# A self-adjoint operator and an isometry that intertwines it

Let `V : E → F` be an isometry, `H` a self-adjoint operator on `F` and `L` an operator on `E` with
`H V = V L`. Then the range of `V` reduces `H`, and the quadratic form of `H` is that of `L` on the
coordinates `V† x` plus that of `H` on the part of `x` orthogonal to the range.

## Main results

* `ContinuousLinearMap.commute_comp_adjoint_of_comp_eq`: `H` commutes with the projection `V V†`.
* `ContinuousLinearMap.inner_apply_eq_add_of_comp_eq`: the splitting of the quadratic form.
* `ContinuousLinearMap.mul_norm_sq_le_re_inner_of_comp_eq`: a lower bound from the two parts.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {V : E →L[𝕜] F} {H : F →L[𝕜] F} {L : E →L[𝕜] E}

/-- The adjoint of an isometry kills the part off its range. -/
theorem adjoint_apply_sub_apply (hV : V† ∘L V = 1) (x : F) : (V†) (x - V ((V†) x)) = 0 := by
  rw [map_sub, sub_eq_zero]
  exact (DFunLike.congr_fun hV ((V†) x)).symm

/-- The squared norm splits along the range of an isometry. -/
theorem norm_sq_eq_add_of_adjoint_comp_self (hV : V† ∘L V = 1) (x : F) :
    ‖x‖ ^ 2 = ‖(V†) x‖ ^ 2 + ‖x - V ((V†) x)‖ ^ 2 := by
  have hn : ‖V ((V†) x)‖ = ‖(V†) x‖ :=
    (norm_map_iff_adjoint_comp_self V).2 hV _
  have h : ⟪V ((V†) x), x - V ((V†) x)⟫_𝕜 = 0 := by
    rw [← adjoint_inner_right, adjoint_apply_sub_apply hV, inner_zero_right]
  rw [← hn]
  have := norm_add_pow_two (𝕜 := 𝕜) (V ((V†) x)) (x - V ((V†) x))
  rw [add_sub_cancel, h, map_zero, mul_zero, add_zero] at this
  exact this

/-- If an isometry intertwines a self-adjoint operator with some operator, then its range reduces
the self-adjoint operator. -/
theorem commute_comp_adjoint_of_comp_eq (hH : IsSelfAdjoint H) (h : H ∘L V = V ∘L L)
    (hV : V† ∘L V = 1) : Commute H (V ∘L V†) := by
  have h₁ : H * (V ∘L V†) = V ∘L L ∘L V† := by
    change H ∘L V ∘L V† = _
    rw [← comp_assoc, h, comp_assoc]
  have h₂ : V† ∘L H = L† ∘L V† := by
    have := congrArg adjoint h
    rwa [adjoint_comp, adjoint_comp, hH.adjoint_eq] at this
  have h₃ : L = V† ∘L H ∘L V := by rw [h, ← comp_assoc, hV]; rfl
  have h₄ : L† = L := by
    rw [h₃, adjoint_comp, adjoint_comp, adjoint_adjoint, hH.adjoint_eq, comp_assoc]
  refine h₁.trans ?_
  change _ = (V ∘L V†) ∘L H
  rw [comp_assoc, h₂, h₄]

/-- The quadratic form of a self-adjoint operator splits along the range of an isometry that
intertwines it. -/
theorem inner_apply_eq_add_of_comp_eq (hH : IsSelfAdjoint H) (h : H ∘L V = V ∘L L)
    (hV : V† ∘L V = 1) (x : F) :
    ⟪x, H x⟫_𝕜 = ⟪(V†) x, L ((V†) x)⟫_𝕜 + ⟪x - V ((V†) x), H (x - V ((V†) x))⟫_𝕜 := by
  have hHV (y : E) : H (V y) = V (L y) := DFunLike.congr_fun h y
  have hr := adjoint_apply_sub_apply hV x
  set r := x - V ((V†) x) with hr'
  have h₁ : ⟪r, V (L ((V†) x))⟫_𝕜 = 0 := by
    rw [← adjoint_inner_left, hr, inner_zero_left]
  have h₂ : ⟪V ((V†) x), H r⟫_𝕜 = 0 := by
    rw [← adjoint_inner_left, hH.adjoint_eq, hHV, ← adjoint_inner_right, hr, inner_zero_right]
  have h₃ : ⟪V ((V†) x), V (L ((V†) x))⟫_𝕜 = ⟪(V†) x, L ((V†) x)⟫_𝕜 := by
    rw [← adjoint_inner_right]
    exact congrArg _ (DFunLike.congr_fun hV _)
  conv_lhs => rw [show x = V ((V†) x) + r from (add_sub_cancel _ _).symm]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hHV, h₁, h₂, h₃, add_zero,
    zero_add]

/-- A self-adjoint operator is bounded below by `c`, if it is so on the coordinates of an isometry
that intertwines it and on the vectors orthogonal to the range. -/
theorem mul_norm_sq_le_re_inner_of_comp_eq (hH : IsSelfAdjoint H) (h : H ∘L V = V ∘L L)
    (hV : V† ∘L V = 1) {c : ℝ} (hL : ∀ y, c * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, L y⟫_𝕜)
    (hr : ∀ r ∈ (LinearMap.range V.toLinearMap)ᗮ, c * ‖r‖ ^ 2 ≤ RCLike.re ⟪r, H r⟫_𝕜) (x : F) :
    c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H x⟫_𝕜 := by
  rw [inner_apply_eq_add_of_comp_eq hH h hV, norm_sq_eq_add_of_adjoint_comp_self hV x, map_add,
    mul_add]
  refine add_le_add (hL _) (hr _ ?_)
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨y, rfl⟩
  exact (adjoint_inner_right V y _).symm.trans
    (by rw [adjoint_apply_sub_apply hV, inner_zero_right])

end ContinuousLinearMap
