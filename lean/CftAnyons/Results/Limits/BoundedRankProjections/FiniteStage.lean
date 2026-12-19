/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RankBoundedProjection
public import CftAnyons.ForMathlib.ProjectionCoefficients
public import Mathlib.Analysis.CStarAlgebra.Basic

/-! # Finite-stage norm estimate for bounded rank projections -/

@[expose] public section

open scoped InnerProductSpace
open ContinuousLinearMap

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "𝓑" => H →L[ℂ] H

private theorem compression_norm_sq {a q : 𝓑} (hq : IsStarProjection q)
    {c : ℂ} (hc : q * (star a * a) * q = c • q) (v : H) :
    ‖a (q v)‖ ^ 2 = c.re * ‖q v‖ ^ 2 := by
  have h := DFunLike.congr_fun hc (q v)
  change q ((star a * a) (q (q v))) = c • q (q v) at h
  have hid : q (q v) = q v := DFunLike.congr_fun hq.isIdempotentElem.eq v
  rw [hid] at h
  calc
    ‖a (q v)‖ ^ 2 = (⟪q v, (star a * a) (q v)⟫_ℂ).re :=
      (re_inner_star_mul_self a _).symm
    _ = (⟪q v, q ((star a * a) (q v))⟫_ℂ).re := by
      rw [← hq.isSelfAdjoint.star_eq, star_eq_adjoint, adjoint_inner_right, ← star_eq_adjoint,
        hq.isSelfAdjoint.star_eq, hid]
    _ = _ := by
      rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K]
      change (c * (‖q v‖ : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]

/-- The sum of squared norms of a contractive column restricted to a rank-bounded projection
is bounded by its rank in the stage algebra.
`module: bounded-rank-projections-vanish.finite_stage` -/
theorem HasRankLE.sum_norm_mul_sq_le
    (B : StarSubalgebra ℂ 𝓑) (r : ℕ) (p : 𝓑) (hp : HasRankLE B r p)
    {k : ℕ} (a : Fin k → 𝓑) (ha : ∀ i, a i ∈ B) (h1 : ∑ i, star (a i) * a i ≤ 1) :
    ∑ i, ‖a i * p‖ ^ 2 ≤ r := by
  classical
  have hp' := hp.isStarProjection
  obtain ⟨m, hm, q, hq, _, rfl⟩ := hp
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice fun j ↦
    exists_norm_eq_one_of_isStarProjection (hq j).2.1 (hq j).2.2.1
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice fun i : Fin k ↦ Classical.axiomOfChoice fun j : Fin m ↦
    (hq j).2.2.2 (star (a i) * a i) (mul_mem (star_mem (ha i)) (ha i))
  have hs (i : Fin k) (j : Fin m) (v : H) := compression_norm_sq (hq j).2.1 (hc i j) v
  have hcu (i : Fin k) (j : Fin m) : (c i j).re = ‖a i (u j)‖ ^ 2 := by
    simpa only [(hu j).1, (hu j).2, one_pow, mul_one] using (hs i j (u j)).symm
  have hcn (i : Fin k) (j : Fin m) : 0 ≤ (c i j).re := hcu i j ▸ sq_nonneg _
  have hcol (j : Fin m) : ∑ i, (c i j).re ≤ 1 := by
    simpa only [hcu, (hu j).2, one_pow] using sum_norm_apply_sq_le a h1 (u j)
  have hqv (v : H) : ∑ j, ‖q j v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    calc
      _ = ‖(∑ j, q j) v‖ ^ 2 := by
        rw [← re_inner_apply_of_isStarProjection hp', sum_apply, inner_sum,
          ← Complex.reCLM_apply, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (re_inner_apply_of_isStarProjection (hq j).2.1 v).symm
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [one_mul] using le_of_opNorm_le _ (hp'.norm_le _) v) 2
  have hi (i : Fin k) : ‖a i * (∑ j, q j)‖ ^ 2 ≤ ∑ j, (c i j).re := by
    have hcSum : 0 ≤ ∑ j, (c i j).re := Finset.sum_nonneg fun j _ ↦ hcn i j
    have hbound : ‖a i * (∑ j, q j)‖ ≤ Real.sqrt (∑ j, (c i j).re) := by
      apply opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro v
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hcSum, Finset.mul_sum, sum_apply]
      have htri := norm_sum_le Finset.univ (fun j ↦ (a i * q j) v)
      refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
      exact (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ ↦ hcn i j)
        (fun j _ ↦ sq_nonneg ‖q j v‖) (fun j _ ↦ (hs i j v).le)).trans
        (mul_le_mul_of_nonneg_left (hqv v) hcSum)
    exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (Real.sq_sqrt hcSum)
  calc
    _ ≤ ∑ i, ∑ j, (c i j).re := Finset.sum_le_sum fun i _ ↦ hi i
    _ = ∑ j, ∑ i, (c i j).re := Finset.sum_comm
    _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hcol j
    _ ≤ (r : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hm

end CftAnyons
