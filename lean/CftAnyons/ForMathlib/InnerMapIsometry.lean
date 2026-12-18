/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Maps that preserve inner products are linear isometries

A map `f : E → F` between inner product spaces with `⟪f x, f y⟫ = ⟪x, y⟫` for all `x` and `y` is
additive and homogeneous, so it is a linear isometry.

## Main definitions

* `LinearIsometry.ofInnerMap`: the linear isometry of an inner-product-preserving map.
-/

@[expose] public section

open scoped InnerProductSpace

namespace LinearIsometry

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {f : E → F}

/-- A map that preserves inner products is additive. -/
theorem map_add_of_inner_map_map (h : ∀ x y, ⟪f x, f y⟫_𝕜 = ⟪x, y⟫_𝕜) (x y : E) :
    f (x + y) = f x + f y := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := 𝕜)]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, h]
  ring

/-- A map that preserves inner products is homogeneous. -/
theorem map_smul_of_inner_map_map (h : ∀ x y, ⟪f x, f y⟫_𝕜 = ⟪x, y⟫_𝕜) (c : 𝕜) (x : E) :
    f (c • x) = c • f x := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := 𝕜)]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h]
  ring

/-- A map that preserves inner products, as a linear isometry. -/
def ofInnerMap (f : E → F) (h : ∀ x y, ⟪f x, f y⟫_𝕜 = ⟪x, y⟫_𝕜) : E →ₗᵢ[𝕜] F :=
  LinearMap.isometryOfInner
    { toFun := f
      map_add' := map_add_of_inner_map_map h
      map_smul' := map_smul_of_inner_map_map h } h

@[simp]
theorem coe_ofInnerMap (h : ∀ x y, ⟪f x, f y⟫_𝕜 = ⟪x, y⟫_𝕜) : ⇑(ofInnerMap f h) = f := rfl

end LinearIsometry
