/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# Powers of a contraction on a Hilbert space

The powers of a symmetric contraction `A` converge strongly to zero on the orthogonal complement of
the fixed space of `A ^ 2`. The powers of a positive contraction converge strongly to the orthogonal
projection onto its fixed space.
-/

public section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {A : E →L[𝕜] E}

/-- A power of a symmetric operator is symmetric. -/
private theorem inner_pow_left (hA : A.IsSymmetric) (n : ℕ) (u v : E) :
    inner 𝕜 ((A ^ n) u) v = inner 𝕜 u ((A ^ n) v) := by
  have h := hA.pow n
  rw [← toLinearMap_pow] at h
  exact h u v

/-- The norms along an orbit of a contraction decrease. -/
private theorem antitone_norm_pow_apply (hn : ‖A‖ ≤ 1) (x : E) :
    Antitone fun n ↦ ‖(A ^ n) x‖ := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [pow_succ', mul_apply_eq_comp]
  simpa using A.le_of_opNorm_le hn ((A ^ n) x)

/-- A vector fixed by the square of a positive operator is fixed by the operator. -/
theorem IsPositive.apply_eq_self_of_apply_apply_eq_self (hA : A.IsPositive) {y : E}
    (hy : A (A y) = y) : A y = y := by
  have h := hA.re_inner_nonneg_left (A y - y)
  have e : A (A y - y) = -(A y - y) := by rw [map_sub, hy, neg_sub]
  rw [e, inner_neg_left, map_neg, inner_self_eq_norm_sq, neg_nonneg] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h.antisymm (sq_nonneg _))))

variable [CompleteSpace E]

/-- The powers of a symmetric contraction `A` tend to zero on every vector orthogonal to the fixed
vectors of `A ^ 2`. -/
theorem tendsto_pow_apply_zero_of_isSymmetric (hA : A.IsSymmetric) (hn : ‖A‖ ≤ 1) {x : E}
    (hx : ∀ y, A (A y) = y → inner 𝕜 y x = 0) : Tendsto (fun n ↦ (A ^ n) x) atTop (𝓝 0) := by
  have hB : ‖A * A‖ ≤ 1 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg A])
  have hpow (n : ℕ) : (A * A)^[n] x = (A ^ n) ((A ^ n) x) := by
    rw [← mul_apply_eq_comp, ← pow_add, ← two_mul, pow_mul, pow_two, ← FunLike.coe_pow_eq_iterate]
  -- the averages of `‖A ^ n x‖ ^ 2` tend to zero by the mean ergodic theorem for `A * A`
  have hav := (A * A).tendsto_birkhoffAverage_orthogonalProjection hB x
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.2
    ((Submodule.mem_orthogonal _ _).2 fun y hy ↦ hx y (by simpa using hy))] at hav
  have h1 : Tendsto (fun N ↦ RCLike.re (inner 𝕜 (birkhoffAverage 𝕜 (A * A) _root_.id N x) x)) atTop
      (𝓝 0) := by
    simpa [Function.comp_def] using!
      (RCLike.continuous_re.tendsto _).comp (hav.inner (tendsto_const_nhds (x := x)) (𝕜 := 𝕜))
  have h2 (N : ℕ) (hN : 0 < N) :
      ‖(A ^ N) x‖ ^ 2 ≤ RCLike.re (inner 𝕜 (birkhoffAverage 𝕜 (A * A) _root_.id N x) x) := by
    have : RCLike.re (inner 𝕜 (birkhoffAverage 𝕜 (A * A) _root_.id N x) x)
        = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖(A ^ n) x‖ ^ 2 := by
      simp only [birkhoffAverage, birkhoffSum, _root_.id, inner_smul_left, sum_inner, map_inv₀,
        RCLike.conj_natCast, hpow, inner_pow_left hA, ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
      rw [← RCLike.ofReal_natCast, ← RCLike.ofReal_inv, RCLike.re_ofReal_mul, map_sum]
    rw [this, le_inv_mul_iff₀ (by exact_mod_cast hN)]
    calc (N : ℝ) * ‖(A ^ N) x‖ ^ 2 = ∑ n ∈ Finset.range N, ‖(A ^ N) x‖ ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun n hk ↦
        pow_le_pow_left₀ (norm_nonneg _) (antitone_norm_pow_apply hn x (Finset.mem_range.1 hk).le) 2
  have h3 : Tendsto (fun n ↦ ‖(A ^ n) x‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ((eventually_gt_atTop 0).mono h2)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using h3.sqrt

/-- The powers of a positive contraction converge strongly to the orthogonal projection onto the
subspace `M` of its fixed vectors. -/
theorem IsPositive.tendsto_pow_apply (hA : A.IsPositive) (hn : ‖A‖ ≤ 1) {M : Submodule 𝕜 E}
    [M.HasOrthogonalProjection] (hM : ∀ y, y ∈ M ↔ A y = y) (x : E) :
    Tendsto (fun n ↦ (A ^ n) x) atTop (𝓝 (M.starProjection x)) := by
  have hfix (n : ℕ) : (A ^ n) (M.starProjection x) = M.starProjection x := by
    rw [FunLike.coe_pow_eq_iterate]
    exact Function.iterate_fixed ((hM _).1 (M.starProjection_apply_mem x)) n
  have h := tendsto_pow_apply_zero_of_isSymmetric hA.isSymmetric hn
    (x := x - M.starProjection x) fun y hy ↦
      M.sub_starProjection_mem_orthogonal x y
        ((hM y).2 (hA.apply_eq_self_of_apply_apply_eq_self hy))
  simpa [map_sub, hfix] using h.add_const (M.starProjection x)

end ContinuousLinearMap
