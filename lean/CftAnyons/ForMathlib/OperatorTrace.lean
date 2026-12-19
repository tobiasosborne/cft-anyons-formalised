/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The trace pairing on a finite-dimensional algebra of operators -/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The trace as a linear functional on continuous linear endomorphisms. -/
noncomputable def traceₗ : (K →L[ℂ] K) →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ K).comp (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := K)).symm.toLinearMap

/-- The trace of a continuous linear map is the trace of the underlying linear map. -/
@[simp] theorem traceₗ_apply (A : K →L[ℂ] K) : traceₗ A = LinearMap.trace ℂ K A := rfl

/-- The operator trace is cyclic. -/
theorem traceₗ_mul_comm (A B : K →L[ℂ] K) : traceₗ (A * B) = traceₗ (B * A) :=
  LinearMap.trace_mul_comm ℂ A.toLinearMap B.toLinearMap

/-- Taking the adjoint conjugates the trace. -/
theorem traceₗ_star (A : K →L[ℂ] K) : traceₗ (star A) = star (traceₗ A) := by
  let b := stdOrthonormalBasis ℂ K
  simp only [traceₗ_apply, LinearMap.trace_eq_sum_inner _ b, coe_coe, star_sum,
    star_eq_adjoint, adjoint_inner_right]
  exact Finset.sum_congr rfl fun j _ ↦ (inner_conj_symm (A (b j)) (b j)).symm

/-- The trace of a product with an adjoint is the sum of the corresponding column pairings. -/
theorem traceₗ_star_mul_eq_sum_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ K)
    (A B : K →L[ℂ] K) : traceₗ (star A * B) = ∑ j, ⟪A (b j), B (b j)⟫_ℂ := by
  simp only [traceₗ_apply, LinearMap.trace_eq_sum_inner _ b, coe_coe, mul_apply_eq_comp,
    star_eq_adjoint, adjoint_inner_right]

/-- The trace of a square is zero only when the operator is zero. -/
theorem eq_zero_of_traceₗ_star_mul_self_eq_zero (A : K →L[ℂ] K)
    (h : traceₗ (star A * A) = 0) : A = 0 := by
  let b := stdOrthonormalBasis ℂ K
  have hn := congrArg Complex.re h
  rw [traceₗ_star_mul_eq_sum_inner b, Complex.re_sum, Complex.zero_re] at hn
  change (∑ j, RCLike.re ⟪A (b j), A (b j)⟫_ℂ) = 0 at hn
  simp only [inner_self_eq_norm_sq] at hn
  apply coe_injective
  apply b.toBasis.ext
  intro j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖A (b k)‖).mp hn
    j (Finset.mem_univ _)
  simpa using hj

end ContinuousLinearMap

namespace StarSubalgebra

open ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- Every Hermitian linear functional on a finite-dimensional star subalgebra
has a self-adjoint density for the ambient trace pairing. -/
theorem exists_isSelfAdjoint_traceₗ_mul_eq (D : StarSubalgebra ℂ (K →L[ℂ] K))
    (ℓ : D →ₗ[ℂ] ℂ) (hℓ : ∀ F, ℓ (star F) = star (ℓ F)) :
    ∃ Y : D, IsSelfAdjoint (Y : K →L[ℂ] K) ∧
      ∀ F : D, traceₗ ((Y : K →L[ℂ] K) * (F : K →L[ℂ] K)) = ℓ F := by
  let τ : D →ₗ[ℂ] ℂ := traceₗ.comp D.subtype.toLinearMap
  let φ : D →ₗ[ℂ] Module.Dual ℂ D := (LinearMap.mul ℂ D).compr₂ τ
  have hφ (Y F : D) : φ Y F = traceₗ ((Y : K →L[ℂ] K) * (F : K →L[ℂ] K)) := rfl
  have hinj : Function.Injective φ := by
    apply (LinearMap.ker_eq_bot (f := φ)).mp
    apply (LinearMap.ker_eq_bot' (f := φ)).mpr
    intro Y hY
    have hz := DFunLike.congr_fun hY (star Y)
    rw [hφ, LinearMap.zero_apply, traceₗ_mul_comm] at hz
    exact Subtype.ext (eq_zero_of_traceₗ_star_mul_self_eq_zero _ hz)
  let : FiniteDimensional ℂ D := .of_injective D.subtype.toLinearMap Subtype.val_injective
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm) (f := φ)).mp hinj
  obtain ⟨Y, hY⟩ := hsurj ℓ
  have he (F : D) : traceₗ ((Y : K →L[ℂ] K) * (F : K →L[ℂ] K)) = ℓ F := DFunLike.congr_fun hY F
  refine ⟨Y, ?_, he⟩
  have hs : star Y = Y := hinj <| by
    apply LinearMap.ext
    intro F
    change traceₗ (star (Y : K →L[ℂ] K) * (F : K →L[ℂ] K)) =
      traceₗ ((Y : K →L[ℂ] K) * (F : K →L[ℂ] K))
    have hh : traceₗ (star (Y : K →L[ℂ] K) * (F : K →L[ℂ] K)) =
        star (traceₗ ((Y : K →L[ℂ] K) * (star F : D).val)) := by
      rw [← traceₗ_star, star_mul]
      change _ = traceₗ (star (star (F : K →L[ℂ] K)) * star (Y : K →L[ℂ] K))
      rw [star_star, traceₗ_mul_comm]
    rw [hh]
    rw [he, hℓ, star_star, he]
  exact congrArg Subtype.val hs

end StarSubalgebra
