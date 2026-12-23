/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import CftAnyons.ForMathlib.InnerProductFamily
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Intertwiners between representations of a monoid with involution

A representation of a monoid `S` with involution on a Hilbert space `K` is a homomorphism
`S →⋆* (K →L[𝕜] K)` of monoids with involution. No linear structure of `S` is needed. The file
constructs bounded intertwiners of two representations from the orbits of one vector in each.

* `StarMonoidHom.exists_intertwiner_of_norm_le`: if the linear combinations of the orbit of `χ` are
  bounded in norm by those of the orbit of `η`, then a bounded intertwiner maps `η` to `χ`.
* `StarMonoidHom.exists_isometry_of_inner_eq`: if `η` is cyclic and both vectors have the same
  matrix coefficients, then an isometric intertwiner maps `η` to `χ`.
-/

@[expose] public section

open Finsupp

namespace StarMonoidHom

variable {𝕜 S K L : Type*} [RCLike 𝕜] [Monoid S] [StarMul S]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [CompleteSpace L]

/-- Inner products of two vectors that are moved by a representation are matrix coefficients. -/
theorem inner_apply_apply (ρ : S →⋆* (K →L[𝕜] K)) (s t : S) (x y : K) :
    inner 𝕜 (ρ s x) (ρ t y) = inner 𝕜 x (ρ (star s * t) y) := by
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- The inner product of two linear combinations of orbits in terms of matrix coefficients. -/
theorem inner_linearCombination (ρ : S →⋆* (K →L[𝕜] K)) (x y : K) (c : S →₀ 𝕜) :
    inner 𝕜 (linearCombination 𝕜 (fun s ↦ ρ s x) c) (linearCombination 𝕜 (fun s ↦ ρ s y) c) =
      ∑ s ∈ c.support, ∑ t ∈ c.support,
        starRingEnd 𝕜 (c s) * (c t * inner 𝕜 x (ρ (star s * t) y)) := by
  simp only [linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, inner_apply_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

/-- A representation permutes the linear combinations of an orbit. -/
theorem apply_linearCombination (ρ : S →⋆* (K →L[𝕜] K)) (x : K) (s : S) (c : S →₀ 𝕜) :
    ρ s (linearCombination 𝕜 (fun t ↦ ρ t x) c) =
      linearCombination 𝕜 (fun t ↦ ρ t x) (c.mapDomain (s * ·)) := by
  rw [linearCombination_mapDomain]
  refine (Finsupp.apply_linearCombination 𝕜 (ρ s).toLinearMap _ c).trans ?_
  congr 2
  ext t
  simp

/-- If the linear combinations of the orbit of `χ` are bounded in norm by the same linear
combinations of the orbit of `η`, then a bounded intertwiner maps `η` to `χ`. It vanishes on the
orthogonal complement of the orbit of `η`. -/
theorem exists_intertwiner_of_norm_le (ρ : S →⋆* (K →L[𝕜] K)) (σ : S →⋆* (L →L[𝕜] L)) {η : K}
    {χ : L} (h : ∀ c : S →₀ 𝕜, ‖linearCombination 𝕜 (fun s ↦ σ s χ) c‖ ≤
      ‖linearCombination 𝕜 (fun s ↦ ρ s η) c‖) :
    ∃ D : K →L[𝕜] L, (∀ s, D ∘L ρ s = σ s ∘L D) ∧ D η = χ := by
  let e := linearCombination 𝕜 (fun s ↦ ρ s η)
  let f := linearCombination 𝕜 (fun s ↦ σ s χ)
  let U := LinearMap.range e
  -- the map `e c + y ↦ f c`, for `y` orthogonal to the orbit, is densely defined and contractive
  let e' : (S →₀ 𝕜) × Uᗮ →ₗ[𝕜] K := e.coprod Uᗮ.subtype
  let f' : (S →₀ 𝕜) × Uᗮ →ₗ[𝕜] L := f ∘ₗ LinearMap.fst 𝕜 _ _
  have he' : DenseRange e' := by
    change Dense (LinearMap.range e' : Set K)
    rw [LinearMap.range_coprod, Submodule.range_subtype,
      Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      ← Submodule.inf_orthogonal, Submodule.inf_orthogonal_eq_bot]
  have hf' : ∃ C, ∀ x, ‖f' x‖ ≤ C * ‖e' x‖ := by
    refine ⟨1, fun ⟨c, y⟩ ↦ (h c).trans ?_⟩
    have hy : inner 𝕜 (e c) (y : K) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self e c) y.2
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ hy
    rw [one_mul]
    change ‖e c‖ ≤ ‖e c + y‖
    nlinarith [norm_nonneg (e c), norm_nonneg (e c + y), norm_nonneg (y : K)]
  have hD (c : S →₀ 𝕜) (y : Uᗮ) : f'.extendOfNorm e' (e c + y) = f c :=
    LinearMap.extendOfNorm_eq he' hf' (c, y)
  -- the complement of the orbit is invariant
  have hU (s : S) (y : Uᗮ) : ρ s y ∈ Uᗮ := by
    refine (Submodule.mem_orthogonal _ _).mpr ?_
    rintro _ ⟨c, rfl⟩
    rw [← star_star s, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, apply_linearCombination]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self e _) y.2
  refine ⟨f'.extendOfNorm e', fun s ↦ ContinuousLinearMap.ext fun x ↦ ?_, ?_⟩
  · refine he'.induction_on (p := fun x ↦ (f'.extendOfNorm e' ∘L ρ s) x =
      (σ s ∘L f'.extendOfNorm e') x) x (isClosed_eq (by fun_prop) (by fun_prop)) fun ⟨c, y⟩ ↦ ?_
    change f'.extendOfNorm e' (ρ s (e c + y)) = σ s (f'.extendOfNorm e' (e c + y))
    rw [map_add, hD, apply_linearCombination, apply_linearCombination]
    exact hD _ ⟨ρ s y, hU s y⟩
  · simpa [e, f] using hD (Finsupp.single 1 1) 0

/-- If the orbit of `η` spans a dense subspace and `η` and `χ` have the same matrix coefficients,
then an isometric intertwiner maps `η` to `χ`. -/
theorem exists_isometry_of_inner_eq (ρ : S →⋆* (K →L[𝕜] K)) (σ : S →⋆* (L →L[𝕜] L)) {η : K}
    {χ : L} (hη : Dense (Submodule.span 𝕜 (Set.range fun s ↦ ρ s η) : Set K))
    (h : ∀ s, inner 𝕜 χ (σ s χ) = inner 𝕜 η (ρ s η)) :
    ∃ V : K →ₗᵢ[𝕜] L, (∀ s x, V (ρ s x) = σ s (V x)) ∧ V η = χ := by
  obtain ⟨V, hV⟩ := exists_linearIsometry_of_inner_eq (fun s ↦ ρ s η) (fun s ↦ σ s χ) hη
    fun s t ↦ by rw [inner_apply_apply, inner_apply_apply, h]
  refine ⟨V, fun s x ↦ ?_, by simpa using hV 1⟩
  refine DFunLike.congr_fun (f := V.toContinuousLinearMap ∘L ρ s)
    (g := σ s ∘L V.toContinuousLinearMap) (ContinuousLinearMap.ext_on hη ?_) x
  rintro _ ⟨t, rfl⟩
  change V (ρ s (ρ t η)) = σ s (V (ρ t η))
  rw [hV, ← mul_apply_eq_comp, ← map_mul, hV, map_mul, mul_apply_eq_comp]

end StarMonoidHom
