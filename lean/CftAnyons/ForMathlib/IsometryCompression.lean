/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Compression by an isometry does not increase the operator norm -/

@[expose] public section

open scoped InnerProduct

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- An isometry between Hilbert spaces, given by `V† V = 1`, has norm at most `1`.
Auxiliary to `module: two-stage-band.band`. -/
theorem norm_le_one_of_adjoint_comp_self {V : E →L[𝕜] F} (hV : V† ∘L V = 1) : ‖V‖ ≤ 1 :=
  V.opNorm_le_bound zero_le_one fun x ↦ by
    rw [V.norm_map_iff_adjoint_comp_self.2 hV, one_mul]

/-- A unitary operator has norm at most `1`, also on the zero space.
Auxiliary to `module: transition-gate-rules.products_continuous`. -/
theorem norm_le_one_of_mem_unitary {a : E →L[𝕜] E} (ha : a ∈ unitary (E →L[𝕜] E)) : ‖a‖ ≤ 1 :=
  norm_le_one_of_adjoint_comp_self (Unitary.star_mul_self_of_mem ha)

/-- Compressing an operator by an isometry does not increase its norm.
Auxiliary to `module: two-stage-band.band`. -/
theorem norm_adjoint_comp_comp_le {V : E →L[𝕜] F} (hV : V† ∘L V = 1) (A : F →L[𝕜] F) :
    ‖V† ∘L A ∘L V‖ ≤ ‖A‖ := by
  have h := norm_le_one_of_adjoint_comp_self hV
  calc
    ‖V† ∘L A ∘L V‖ ≤ ‖V†‖ * ‖A ∘L V‖ := opNorm_comp_le _ _
    _ ≤ ‖A ∘L V‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg _) h
    _ ≤ ‖A‖ := (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h)

end ContinuousLinearMap
