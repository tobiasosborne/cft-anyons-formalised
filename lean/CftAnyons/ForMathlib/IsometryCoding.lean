/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import CftAnyons.ForMathlib.VonNeumannAlgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Coding a sequence of operators by isometries with orthogonal ranges

A bounded sequence in a von Neumann algebra that contains infinitely many isometries `s n` with
orthogonal ranges is recovered, up to scalar factors, from one element `a` as `a * s n`.
-/

@[expose] public section

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An isometry has norm at most one. -/
theorem ContinuousLinearMap.norm_le_one_of_star_mul_self_eq_one {s : H →L[ℂ] H}
    (hs : star s * s = 1) : ‖s‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [sq, ← CStarRing.norm_star_mul_self, hs, one_pow]
  exact norm_id_le

/-- An operator vanishes if it annihilates the ranges of a family `s` and a self-adjoint operator
`e` that fixes the common kernel of the adjoints. -/
theorem ContinuousLinearMap.eq_zero_of_mul_eq_zero_of_ker_star {ι : Type*} {s : ι → H →L[ℂ] H}
    {e x : H →L[ℂ] H} (he : IsSelfAdjoint e) (hse : ∀ ξ, (∀ n, star (s n) ξ = 0) → e ξ = ξ)
    (hxs : ∀ n, x * s n = 0) (hxe : x * e = 0) : x = 0 := by
  refine star_eq_zero.1 (ContinuousLinearMap.ext fun ξ ↦ ?_)
  have h₁ : e * star x = 0 := by simpa [he.star_eq] using congr(star $hxe)
  have h₂ (n : ι) : star (s n) * star x = 0 := by simpa using congr(star $(hxs n))
  rw [← hse (star x ξ) fun n ↦ congr($(h₂ n) ξ)]
  exact congr($h₁ ξ)

namespace VonNeumannAlgebra

variable (M : VonNeumannAlgebra H)

/-- The projection onto the common kernel of the adjoints of a family in a von Neumann algebra
lies in the algebra. -/
theorem exists_isStarProjection_ker_star {ι : Type*} {s : ι → H →L[ℂ] H} (hs : ∀ n, s n ∈ M) :
    ∃ e ∈ M, IsStarProjection e ∧ (∀ n, e * s n = 0) ∧
      ∀ ξ, (∀ n, star (s n) ξ = 0) → e ξ = ξ := by
  let K : Submodule ℂ H := ⨅ n, (star (s n)).ker
  have hKc : IsClosed (K : Set H) := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun n ↦ (star (s n)).isClosed_ker
  have : CompleteSpace K := hKc.completeSpace_coe
  have hK {ξ : H} : ξ ∈ K ↔ ∀ n, star (s n) ξ = 0 := by simp [K]
  have he : IsStarProjection K.starProjection := isStarProjection_starProjection
  refine ⟨K.starProjection, (IsStarProjection.mem_iff he M).2 fun y hy ↦ ?_, he, fun n ↦ ?_,
    fun ξ hξ ↦ Submodule.starProjection_eq_self_iff.2 (hK.2 hξ)⟩
  · rw [Submodule.range_starProjection]
    refine fun ξ hξ ↦ hK.2 fun n ↦ ?_
    simpa [hK.1 hξ n] using congr($((mem_commutant_iff.1 hy) _ (star_mem (hs n))) ξ)
  · have h : star (s n) * K.starProjection = 0 := ContinuousLinearMap.ext fun ξ ↦
      hK.1 (Submodule.starProjection_apply_mem K ξ) n
    simpa [he.isSelfAdjoint.star_eq] using congr(star $h)

/-- A bounded sequence `z` in a von Neumann algebra can be coded in one element `a` of the algebra:
the isometries `s n` with orthogonal ranges recover each `z n` up to a scalar factor. On a
projection `e` orthogonal to all ranges `a` can be prescribed to be the identity. -/
theorem exists_mul_eq_smul {s z : ℕ → H →L[ℂ] H} {e : H →L[ℂ] H} {r : ℝ} (hs : ∀ n, s n ∈ M)
    (hss : ∀ m n, star (s m) * s n = if m = n then 1 else 0) (hz : ∀ n, z n ∈ M)
    (hr : ∀ n, ‖z n‖ ≤ r) (heM : e ∈ M) (he : IsStarProjection e) (hes : ∀ n, e * s n = 0) :
    ∃ a ∈ M, a * e = e ∧ ∀ n, a * s n = (1 / 2 : ℂ) ^ n • z n := by
  let f (n : ℕ) : H →L[ℂ] H := (1 / 2 : ℂ) ^ n • (z n * star (s n))
  have hfM (n : ℕ) : f n ∈ M :=
    M.toStarSubalgebra.smul_mem (mul_mem (hz n) (star_mem (hs n))) _
  have hf : Summable f := by
    refine .of_norm_bounded (summable_geometric_two.mul_right (r * 1)) fun n ↦ ?_
    rw [norm_smul, show ‖(1 / 2 : ℂ) ^ n‖ = (1 / 2) ^ n by simp]
    gcongr
    refine (norm_mul_le _ _).trans (mul_le_mul (hr n) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (hr n)))
    rw [norm_star]
    exact norm_le_one_of_star_mul_self_eq_one (by simp [hss])
  refine ⟨∑' n, f n + e, add_mem ?_ heM, ?_, fun n ↦ ?_⟩
  · exact M.isClosed.mem_of_tendsto hf.hasSum (.of_forall fun t ↦ sum_mem fun n _ ↦ hfM n)
  · have h (n : ℕ) : f n * e = 0 := by
      have h' : star (s n) * e = 0 := by simpa [he.isSelfAdjoint.star_eq] using congr(star $(hes n))
      rw [smul_mul_assoc, mul_assoc, h', mul_zero, smul_zero]
    rw [add_mul, ← hf.tsum_mul_right, he.isIdempotentElem.eq, tsum_congr h, tsum_zero, zero_add]
  · have h (k : ℕ) : f k * s n = if k = n then (1 / 2 : ℂ) ^ n • z n else 0 := by
      rw [smul_mul_assoc, mul_assoc, hss]
      split_ifs with hk
      · rw [mul_one, hk]
      · rw [mul_zero, smul_zero]
    rw [add_mul, ← hf.tsum_mul_right, hes, add_zero, tsum_congr h, tsum_ite_eq]

end VonNeumannAlgebra
