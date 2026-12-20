/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Trace

/-!
# Block operators on the Hilbert direct sum of two spaces

Operators on `WithLp 2 (E × F)` are named by their values on pairs. A block diagonal operator sends
`(x, y)` to `(S x, T y)`, and a corner sends it to `(0, A x)` or to `(C y, 0)`.

## Main results

* `ContinuousLinearMap.adjoint_toLp_of_diag`, `ContinuousLinearMap.adjoint_toLp_of_lower`: the
  adjoints of block diagonal operators and of corners.
* `ContinuousLinearMap.norm_eq_of_lower`, `ContinuousLinearMap.norm_eq_of_upper`: a corner has the
  norm of its block.
* `ContinuousLinearMap.nonneg_of_diag`: a block diagonal operator with positive blocks is positive.
* `LinearMap.trace_eq_add_of_diag`: the trace of a block diagonal map.
-/

@[expose] public section

open WithLp
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']

/-- Two operators on a Hilbert direct sum are equal if they agree on all pairs. -/
theorem ext_toLp {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {T T' : WithLp 2 (E × F) →L[𝕜] G}
    (h : ∀ x y, T (toLp 2 (x, y)) = T' (toLp 2 (x, y))) : T = T' :=
  ContinuousLinearMap.ext fun z ↦ h z.fst z.snd

/-- There is a block diagonal operator with any two given blocks. -/
theorem exists_diag (S : E →L[𝕜] E') (T : F →L[𝕜] F') :
    ∃ D : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E' × F'),
      ∀ x y, D (toLp 2 (x, y)) = toLp 2 (S x, T y) :=
  ⟨(prodContinuousLinearEquiv 2 𝕜 E' F').symm.toContinuousLinearMap ∘L S.prodMap T ∘L
    (prodContinuousLinearEquiv 2 𝕜 E F).toContinuousLinearMap, fun _ _ ↦ rfl⟩

/-- The norm of a lower corner `(x, y) ↦ (0, A x)` is the norm of `A`. -/
theorem norm_eq_of_lower {A : E →L[𝕜] F'} {T : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E' × F')}
    (hT : ∀ x y, T (toLp 2 (x, y)) = toLp 2 (0, A x)) : ‖T‖ = ‖A‖ := by
  refine le_antisymm (T.opNorm_le_bound (norm_nonneg _) fun z ↦ ?_)
    (A.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_)
  · rw [show T z = toLp 2 (0, A z.fst) from hT z.fst z.snd, norm_toLp_snd]
    exact (A.le_opNorm _).trans (by gcongr; exact norm_fst_le _ z)
  · rw [← norm_toLp_snd 2 E' F' (A x), ← hT x 0, ← norm_toLp_fst 2 E F x]
    exact T.le_opNorm _

/-- The norm of an upper corner `(x, y) ↦ (C y, 0)` is the norm of `C`. -/
theorem norm_eq_of_upper {C : F →L[𝕜] E'} {T : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E' × F')}
    (hT : ∀ x y, T (toLp 2 (x, y)) = toLp 2 (C y, 0)) : ‖T‖ = ‖C‖ := by
  refine le_antisymm (T.opNorm_le_bound (norm_nonneg _) fun z ↦ ?_)
    (C.opNorm_le_bound (norm_nonneg _) fun y ↦ ?_)
  · rw [show T z = toLp 2 (C z.snd, 0) from hT z.fst z.snd, norm_toLp_fst]
    exact (C.le_opNorm _).trans (by gcongr; exact norm_snd_le _ z)
  · rw [← norm_toLp_fst 2 E' F' (C y), ← hT 0 y, ← norm_toLp_snd 2 E F y]
    exact T.le_opNorm _

/-- The block diagonal map with two isometric blocks is an isometry. -/
theorem _root_.LinearIsometry.exists_diag (V : E →ₗᵢ[𝕜] E') (W : F →ₗᵢ[𝕜] F') :
    ∃ D : WithLp 2 (E × F) →ₗᵢ[𝕜] WithLp 2 (E' × F'),
      ∀ x y, D (toLp 2 (x, y)) = toLp 2 (V x, W y) := by
  obtain ⟨D, hD⟩ := ContinuousLinearMap.exists_diag V.toContinuousLinearMap W.toContinuousLinearMap
  refine ⟨⟨D.toLinearMap, fun z ↦ ?_⟩, hD⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), prod_norm_sq_eq_of_L2 z,
    show D.toLinearMap z = toLp 2 (V z.fst, W z.snd) from hD z.fst z.snd, prod_norm_sq_eq_of_L2]
  simp

section Adjoint

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']

/-- The adjoint of a block diagonal operator is block diagonal with the adjoint blocks. -/
theorem adjoint_toLp_of_diag {S : E →L[𝕜] E'} {R : F →L[𝕜] F'}
    {T : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E' × F')}
    (hT : ∀ x y, T (toLp 2 (x, y)) = toLp 2 (S x, R y)) (x : E') (y : F') :
    adjoint T (toLp 2 (x, y)) = toLp 2 (adjoint S x, adjoint R y) := by
  refine ext_inner_left 𝕜 fun z ↦ ?_
  rw [adjoint_inner_right, show T z = toLp 2 (S z.fst, R z.snd) from hT z.fst z.snd]
  simp [prod_inner_apply, adjoint_inner_right]

/-- The adjoint of the lower corner of `A` is the upper corner of the adjoint of `A`. -/
theorem adjoint_toLp_of_lower {A : E →L[𝕜] F'}
    {T : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E' × F')}
    (hT : ∀ x y, T (toLp 2 (x, y)) = toLp 2 (0, A x)) (x : E') (y : F') :
    adjoint T (toLp 2 (x, y)) = toLp 2 (adjoint A y, 0) := by
  refine ext_inner_left 𝕜 fun z ↦ ?_
  rw [adjoint_inner_right, show T z = toLp 2 (0, A z.fst) from hT z.fst z.snd]
  simp [prod_inner_apply, adjoint_inner_right]

/-- A block diagonal operator with positive blocks is positive. -/
theorem nonneg_of_diag {S : E →L[𝕜] E} {R : F →L[𝕜] F}
    {T : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F)}
    (hT : ∀ x y, T (toLp 2 (x, y)) = toLp 2 (S x, R y)) (hS : 0 ≤ S) (hR : 0 ≤ R) : 0 ≤ T := by
  rw [nonneg_iff_isPositive, isPositive_def'] at *
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [isSelfAdjoint_iff']
    refine ext_toLp fun x y ↦ ?_
    rw [adjoint_toLp_of_diag hT, hT, isSelfAdjoint_iff'.mp hS.1, isSelfAdjoint_iff'.mp hR.1]
  · rw [reApplyInnerSelf_apply, show T z = toLp 2 (S z.fst, R z.snd) from hT z.fst z.snd,
      prod_inner_apply, map_add]
    exact add_nonneg (hS.2 z.fst) (hR.2 z.snd)

end Adjoint

end ContinuousLinearMap

/-- The trace of a block diagonal map on a Hilbert direct sum is the sum of the two traces. -/
theorem LinearMap.trace_eq_add_of_diag {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {S : E →ₗ[𝕜] E} {R : F →ₗ[𝕜] F} {T : WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)}
    (hT : ∀ x y, T (toLp 2 (x, y)) = toLp 2 (S x, R y)) :
    LinearMap.trace 𝕜 _ T = LinearMap.trace 𝕜 E S + LinearMap.trace 𝕜 F R := by
  rw [← LinearMap.trace_prodMap', ← LinearMap.trace_conj' T (WithLp.linearEquiv 2 𝕜 (E × F))]
  congr 1
  refine LinearMap.ext fun z ↦ ?_
  exact congrArg ofLp (hT z.1 z.2)
