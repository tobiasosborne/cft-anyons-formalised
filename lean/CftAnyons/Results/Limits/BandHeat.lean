/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BandApproximation
public import CftAnyons.Defs.ExtendedTraceNorm
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Algebra.Exponential
import CftAnyons.ForMathlib.HeatPerturbation
import CftAnyons.Results.Carrier.EffectiveHeat
import CftAnyons.Results.Limits.ExtendedTraceNorm

/-!
# Heat and real time of a band approximation

If a nonnegative Hamiltonian `h` has a nonnegative energy `K` as a band, then its heat is close in
trace norm to the heat of `K`, carried over by the comparison map, and the real time evolutions
intertwine up to a small error. The part off the band is the effective heat bound with zero errors
on the band. On the band both heats are contractions, so Duhamel's formula costs `t q` in norm, and
all operators there have rank at most the dimension of the small space.
-/

@[expose] public section

open ContinuousLinearMap NormedSpace
open scoped ENNReal InnerProductSpace

namespace CftAnyons

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [CompleteSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ E] in
/-- Step <1>2: a self-adjoint operator commutes with the projection onto an invariant range. -/
private theorem commute_comp_adjoint {h : E →L[ℂ] E} (hh : IsSelfAdjoint h) {B : X →L[ℂ] E}
    (hB : adjoint B ∘L B = 1) (hr : ∀ x, h (B x) ∈ LinearMap.range B.toLinearMap) :
    Commute h (B ∘L adjoint B) := by
  have hP : IsSelfAdjoint (B ∘L adjoint B) := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]
  have h1 : (B ∘L adjoint B) * (h * (B ∘L adjoint B)) = h * (B ∘L adjoint B) := by
    ext y
    obtain ⟨z, hz⟩ := hr (adjoint B y)
    change B z = h (B (adjoint B y)) at hz
    change B (adjoint B (h (B (adjoint B y)))) = h (B (adjoint B y))
    rw [← hz, show adjoint B (B z) = z from DFunLike.congr_fun hB z]
  have h2 := congrArg star h1
  rw [star_mul, star_mul, hP.star_eq, hh.star_eq, mul_assoc] at h2
  exact h1.symm.trans h2

omit [CompleteSpace X] [FiniteDimensional ℂ E] in
/-- Step <1>7: an operator through a finite-dimensional space has trace norm at most the
dimension of that space times a bound of its norm. -/
private theorem extendedTraceNorm_comp_le (A : X →L[ℂ] E) (D : E →L[ℂ] X) {r : ℝ}
    (hr : ‖A ∘L D‖ ≤ r) :
    extendedTraceNorm (A ∘L D) ≤ ENNReal.ofReal (Module.finrank ℂ X * r) := by
  have hle : LinearMap.range (A ∘L D).toLinearMap ≤ LinearMap.range A.toLinearMap := by
    rintro _ ⟨y, rfl⟩
    exact ⟨D y, rfl⟩
  have : FiniteDimensional ℂ (LinearMap.range (A ∘L D).toLinearMap) :=
    Submodule.finiteDimensional_of_le hle
  refine (extendedTraceNorm_le_finrank_mul (A ∘L D)).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← ofReal_norm]
  gcongr
  exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le _)

omit [FiniteDimensional ℂ E] in
/-- Steps <1>5 to <1>7: the two heats on the band. -/
private theorem extendedTraceNorm_band_sub_le {L K : X →L[ℂ] X} (hL : 0 ≤ L) (hK : 0 ≤ K)
    {B J : X →L[ℂ] E} (hB : ‖B‖ ≤ 1) (hJ : ‖J‖ ≤ 1) {p q t : ℝ} (hp : ‖B - J‖ ≤ p)
    (hq : ‖L - K‖ ≤ q) (ht : 0 ≤ t) :
    extendedTraceNorm (B ∘L exp (-t • L) ∘L adjoint B - J ∘L exp (-t • K) ∘L adjoint J) ≤
      ENNReal.ofReal (Module.finrank ℂ X * (t * q + 2 * p)) := by
  have hp0 : 0 ≤ p := (norm_nonneg _).trans hp
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hq
  have hB' : ‖adjoint B‖ ≤ 1 := (adjoint.norm_map B).trans_le hB
  have hp' : ‖adjoint (B - J)‖ ≤ p := (adjoint.norm_map _).trans_le hp
  have hG : ‖exp (-t • K)‖ ≤ 1 := CStarAlgebra.norm_exp_neg_smul_le_one hK ht
  have hFG : ‖exp (-t • L) - exp (-t • K)‖ ≤ t * q :=
    (CStarAlgebra.norm_exp_neg_smul_sub_le hL hK ht).trans (mul_le_mul_of_nonneg_left hq ht)
  have hn (A : X →L[ℂ] E) (C : X →L[ℂ] X) (D : E →L[ℂ] X) {a c d : ℝ} (ha : ‖A‖ ≤ a)
      (hc : ‖C‖ ≤ c) (hd : ‖D‖ ≤ d) : ‖A ∘L C ∘L D‖ ≤ a * (c * d) :=
    (opNorm_comp_le _ _).trans (mul_le_mul ha ((opNorm_comp_le _ _).trans
      (mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg _).trans hc))) (norm_nonneg _)
      ((norm_nonneg _).trans ha))
  have h₁ := extendedTraceNorm_comp_le B _ (hn B _ _ hB hFG hB')
  have h₂ := extendedTraceNorm_comp_le (B - J) _ (hn (B - J) _ _ hp hG hB')
  have h₃ := extendedTraceNorm_comp_le J _ (hn J _ _ hJ hG hp')
  have he : B ∘L exp (-t • L) ∘L adjoint B - J ∘L exp (-t • K) ∘L adjoint J =
      B ∘L (exp (-t • L) - exp (-t • K)) ∘L adjoint B + (B - J) ∘L exp (-t • K) ∘L adjoint B +
        J ∘L exp (-t • K) ∘L adjoint (B - J) := by
    simp only [comp_sub, sub_comp, map_sub adjoint]
    abel
  rw [he]
  refine (extendedTraceNorm_isNorm _ _ 0).2.1.trans
    ((add_le_add ((extendedTraceNorm_isNorm _ _ 0).2.1.trans (add_le_add h₁ h₂)) h₃).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (congrArg ENNReal.ofReal (by ring)).le

/-- The heat of a nonnegative operator with a nonnegative energy `K` as a band is close in trace
norm to the heat of `K` carried over by the comparison map, and the real time evolutions intertwine
up to `|t| q + 2 p`. The proof does not need the hypothesis `0 ≤ g` of the interface.
`module: band-heat.main` -/
theorem IsBandApproximation.heat {h : E →L[ℂ] E} {K : X →L[ℂ] X} {J : X →ₗᵢ[ℂ] E} {p q g : ℝ}
    (hB : IsBandApproximation h K J.toContinuousLinearMap p q g) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (_hg : 0 ≤ g) :
    (∀ t : ℝ, 0 ≤ t →
      extendedTraceNorm (exp ((-t : ℂ) • h) - J.toContinuousLinearMap ∘L exp ((-t : ℂ) • K) ∘L
          adjoint J.toContinuousLinearMap) ≤
        ENNReal.ofReal (Module.finrank ℂ X * (t * q + 2 * p) +
          Module.finrank ℂ E * Real.exp (-(t * g)))) ∧
    ∀ t : ℝ, ‖exp (((t : ℂ) * Complex.I) • h) ∘L J.toContinuousLinearMap -
        J.toContinuousLinearMap ∘L exp (((t : ℂ) * Complex.I) • K)‖ ≤ |t| * q + 2 * p := by
  obtain ⟨B, hr, hp, hq, hgap⟩ := hB
  have hsa : IsSelfAdjoint h := .of_nonneg hh
  have hBB : adjoint B.toContinuousLinearMap ∘L B.toContinuousLinearMap = 1 :=
    (isometry_iff_adjoint_comp_self _).1 B.isometry
  have hc := commute_comp_adjoint hsa hBB hr
  refine ⟨fun t ht ↦ ?_, fun t ↦ ?_⟩
  · have hL : 0 ≤ adjoint B.toContinuousLinearMap ∘L h ∘L B.toContinuousLinearMap := by
      rw [nonneg_iff_isPositive] at hh ⊢
      exact hh.adjoint_conj _
    have hp0 : 0 ≤ p := (norm_nonneg _).trans hp
    have hq0 : 0 ≤ q := (norm_nonneg _).trans hq
    have h₁ := traceNorm_heat_sub_le h hsa B.toContinuousLinearMap hBB hc g hgap _
      (.of_nonneg hL) 0 0 0 (by simp) (by simpa using hL) B.toContinuousLinearMap
      B.norm_toContinuousLinearMap_le (by simp) t ht
    simp only [mul_zero, zero_mul, add_zero] at h₁
    have h₂ := extendedTraceNorm_band_sub_le hL hK B.norm_toContinuousLinearMap_le
      J.norm_toContinuousLinearMap_le hp hq ht
    have he (Y : E →L[ℂ] E) : exp ((-t : ℂ) • Y) = exp (-t • Y) := by
      rw [← Complex.ofReal_neg, Complex.coe_smul]
    have he' (Y : X →L[ℂ] X) : exp ((-t : ℂ) • Y) = exp (-t • Y) := by
      rw [← Complex.ofReal_neg, Complex.coe_smul]
    rw [he, he', ← sub_add_sub_cancel (exp (-t • h)), add_comm (_ * (t * q + 2 * p)),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (extendedTraceNorm_isNorm _ _ 0).2.1.trans (add_le_add ?_ h₂)
    rw [extendedTraceNorm_eq_traceNorm]
    refine ENNReal.ofReal_le_ofReal (h₁.trans ?_)
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (Real.exp_nonneg _)
  · have h₁ := norm_evolution_sub_le h hsa B.toContinuousLinearMap hBB hc K (.of_nonneg hK) q p hq
      J.toContinuousLinearMap (by rwa [norm_sub_rev]) (-t)
    simpa only [Complex.ofReal_neg, neg_neg, abs_neg, add_comm (2 * p)] using h₁

end CftAnyons
