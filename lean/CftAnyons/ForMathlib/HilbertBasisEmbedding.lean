/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Isometries induced by embeddings of Hilbert basis index sets -/

@[expose] public section

open scoped InnerProductSpace InnerProduct
open ContinuousLinearMap

namespace HilbertBasis

variable {ι κ E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- An embedding of Hilbert basis indices induces a linear isometry whose adjoint
annihilates the remaining basis vectors. -/
theorem exists_isometry_of_embedding (a : HilbertBasis ι ℂ E) (b : HilbertBasis κ ℂ F)
    (f : ι ↪ κ) : ∃ J : E →ₗᵢ[ℂ] F, (∀ i, J (a i) = b (f i)) ∧
      ∀ j ∉ Set.range f, (J.toContinuousLinearMap†) (b j) = 0 := by
  classical
  have h := (b.orthonormal.comp f f.injective).orthogonalFamily
  let J := h.linearIsometry.comp a.repr.toLinearIsometry
  have hJ (i : ι) : J (a i) = b (f i) := by
    simp [J, a.repr_self, LinearIsometry.toSpanSingleton_apply]
  refine ⟨J, hJ, fun j hj ↦ ?_⟩
  apply a.repr.injective
  apply lp.ext
  funext i
  rw [a.repr_apply_apply, adjoint_inner_right, map_zero]
  change ⟪J (a i), b j⟫_ℂ = 0
  rw [hJ, orthonormal_iff_ite.mp b.orthonormal, ite_eq_right (fun eq ↦ hj ⟨i, eq⟩)]

end HilbertBasis
