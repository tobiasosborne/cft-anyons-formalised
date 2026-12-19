/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Contractive factorization through a finite-dimensional Hilbert space -/

@[expose] public section

namespace LinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- A pointwise comparison of norms yields a contractive factorization through the dominating
map, by extending the contraction on its range using the orthogonal projection. -/
theorem exists_contraction_comp_of_norm_le (X : E →ₗ[ℂ] G) (W : E →ₗ[ℂ] F)
    (h : ∀ x, ‖X x‖ ≤ ‖W x‖) :
    ∃ B : F →L[ℂ] G, ‖B‖ ≤ 1 ∧ ∀ x, B (W x) = X x := by
  have hw : Function.Surjective W.rangeRestrict := fun y ↦ by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  have hk : LinearMap.ker W.rangeRestrict ≤ LinearMap.ker X := by
    intro x hx
    have hz : W x = 0 := by
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp (by simpa [hz] using h x))
  let C := W.rangeRestrict.liftOfSurjective hw ⟨X, hk⟩
  have hC x : C (W.rangeRestrict x) = X x :=
    LinearMap.equivOfSurjective_apply _ hk
  let B := C.toContinuousLinearMap.comp W.range.orthogonalProjectionOnto
  have hB x : B (W x) = X x := by
    change C (W.range.orthogonalProjectionOnto (W.rangeRestrict x : W.range)) = X x
    rw [W.range.orthogonalProjectionOnto_mem_subspace_eq_self, hC]
  refine ⟨B, ContinuousLinearMap.opNorm_le_bound B zero_le_one fun y ↦ ?_, hB⟩
  obtain ⟨x, hx⟩ := hw (W.range.orthogonalProjectionOnto y)
  have he : ‖W x‖ = ‖W.range.orthogonalProjectionOnto y‖ :=
    congrArg (fun z : W.range ↦ ‖z‖) hx
  change ‖C (W.range.orthogonalProjectionOnto y)‖ ≤ 1 * ‖y‖
  rw [← hx, hC, one_mul]
  exact (h x).trans (he ▸ W.range.norm_orthogonalProjectionOnto_apply_le y)

/-- A sum of squared norm bounds gives a factorization through a contractive row operator on
the Hilbert space product. -/
theorem exists_contractive_row_of_norm_sq_le (X Y Z : E →ₗ[ℂ] F)
    (h : ∀ x, ‖X x‖ ^ 2 ≤ ‖Y x‖ ^ 2 + ‖Z x‖ ^ 2) :
    ∃ B : WithLp 2 (F × F) →L[ℂ] F, ‖B‖ ≤ 1 ∧ ∀ x, B (WithLp.toLp 2 (Y x, Z x)) = X x := by
  let W := (WithLp.linearEquiv 2 ℂ (F × F)).symm.toLinearMap.comp (Y.prod Z)
  have : FiniteDimensional ℂ (WithLp 2 (F × F)) :=
    FiniteDimensional.of_injective _ (WithLp.linearEquiv 2 ℂ (F × F)).injective
  change ∃ B : WithLp 2 (F × F) →L[ℂ] F, ‖B‖ ≤ 1 ∧ ∀ x, B (W x) = X x
  refine exists_contraction_comp_of_norm_le X W ?_
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  exact h x

end LinearMap
