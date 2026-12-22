/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.ExponentialShift
import CftAnyons.ForMathlib.IsometryConjugation

/-!
# Energy shifts that make convergent heats contractive

Let `B i` be self-adjoint operators whose heats `exp (-B i)`, conjugated by isometries into one
Hilbert space, converge to a contraction in a function `N` that dominates the operator norm and is
subadditive and homogeneous, such as the trace norm. Then there are energy shifts `δ i → 0` that
make the heats positive contractions with the same limit.
-/

@[expose] public section

open ContinuousLinearMap Filter Topology
open NormedSpace (exp)
open scoped ENNReal

namespace ContinuousLinearMap

/-- Self-adjoint operators whose conjugated heats converge to `J X J†` with `‖X‖ ≤ 1`, in a
subadditive and homogeneous `N` above the operator norm, have shifts `δ i ≥ 0` that tend to zero
and make the heats injective positive contractions with the same limit. The shifts are
`log (max 1 ‖exp (-B i)‖)`. -/
theorem exists_shift_tendsto_heat {ι : Type*} {l : Filter ι} {K : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : (G →L[ℂ] G) → ℝ≥0∞) (hN : ∀ T, ‖T‖ₑ ≤ N T) (hadd : ∀ S T, N (S + T) ≤ N S + N T)
    (hsmul : ∀ (c : ℂ) T, N (c • T) = ‖c‖ₑ * N T)
    (j : ∀ i, K i →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G) {B : ∀ i, K i →L[ℂ] K i}
    (hB : ∀ i, IsSelfAdjoint (B i)) {X : H →L[ℂ] H} (hX : ‖X‖ ≤ 1)
    (hJX : N (J.toContinuousLinearMap ∘L X ∘L adjoint J.toContinuousLinearMap) ≠ ⊤)
    (hlim : Tendsto (fun i ↦ N ((j i).toContinuousLinearMap ∘L exp (-B i) ∘L
        adjoint (j i).toContinuousLinearMap -
      J.toContinuousLinearMap ∘L X ∘L adjoint J.toContinuousLinearMap)) l (𝓝 0)) :
    ∃ δ : ι → ℝ, (∀ i, 0 ≤ δ i) ∧ Tendsto δ l (𝓝 0) ∧
      (∀ i, 0 ≤ exp (-(B i + (δ i : ℂ) • (1 : K i →L[ℂ] K i))) ∧
        exp (-(B i + (δ i : ℂ) • (1 : K i →L[ℂ] K i))) ≤ 1 ∧
        Function.Injective ⇑(exp (-(B i + (δ i : ℂ) • (1 : K i →L[ℂ] K i))))) ∧
      Tendsto (fun i ↦ N ((j i).toContinuousLinearMap ∘L
          exp (-(B i + (δ i : ℂ) • (1 : K i →L[ℂ] K i))) ∘L adjoint (j i).toContinuousLinearMap -
        J.toContinuousLinearMap ∘L X ∘L adjoint J.toContinuousLinearMap)) l (𝓝 0) := by
  let E (i) : K i →L[ℂ] K i := exp (-B i)
  let D (i) : G →L[ℂ] G := (j i).toContinuousLinearMap ∘L E i ∘L adjoint (j i).toContinuousLinearMap
  let D₀ : G →L[ℂ] G := J.toContinuousLinearMap ∘L X ∘L adjoint J.toContinuousLinearMap
  have h1 : Tendsto (fun i ↦ N (D i - D₀)) l (𝓝 0) := hlim
  have h2 : Tendsto D l (𝓝 D₀) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun i ↦
      ?_
    simpa only [eDist_eq_eNorm_sub] using hN (D i - D₀)
  have h3 : Tendsto (fun i ↦ ‖E i‖) l (𝓝 ‖X‖) := by
    simpa only [D, D₀, LinearIsometry.norm_toContinuousLinearMap_comp_adjoint] using h2.norm
  let δ (i) : ℝ := Real.log (max 1 ‖E i‖)
  have hm (i) : 0 < max 1 ‖E i‖ := zero_lt_one.trans_le (le_max_left _ _)
  have hδ0 (i) : 0 ≤ δ i := Real.log_nonneg (le_max_left _ _)
  have hδ : Tendsto δ l (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).max h3
    rw [max_eq_left hX] at this
    have h5 := (Real.continuousAt_log one_ne_zero).tendsto.comp this
    rw [Real.log_one] at h5
    exact h5
  have hsa (i) : IsSelfAdjoint (-(B i + (δ i : ℂ) • (1 : K i →L[ℂ] K i))) :=
    ((hB i).add (IsSelfAdjoint.smul (R := ℂ) (Complex.conj_ofReal (δ i))
      (IsSelfAdjoint.one _))).neg
  have he (i) : exp (-(B i + (δ i : ℂ) • (1 : K i →L[ℂ] K i))) =
      ((Real.exp (-δ i) : ℝ) : ℂ) • E i := by
    have h5 := CftAnyons.exp_shift (B i) 1 (δ i)
    simpa only [Complex.ofReal_one, neg_smul, one_smul, one_mul, neg_mul] using h5
  have hn (i) : ‖exp (-(B i + (δ i : ℂ) • (1 : K i →L[ℂ] K i)))‖ ≤ 1 := by
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
      Real.exp_log (hm i)]
    exact (inv_mul_le_iff₀ (hm i)).2 (by rw [mul_one]; exact le_max_right _ _)
  refine ⟨δ, hδ0, hδ, fun i ↦ CftAnyons.exp_heat_facts (hsa i) (hn i), ?_⟩
  have hc1 (i) : ‖((Real.exp (-δ i) : ℝ) : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (hδ0 i)))
  have hc0 : Tendsto (fun i ↦ ‖((Real.exp (-δ i) - 1 : ℝ) : ℂ)‖ₑ * N D₀) l (𝓝 0) := by
    have hc : Tendsto (fun i ↦ Real.exp (-δ i)) l (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp hδ.neg
    have : Tendsto (fun i ↦ ‖((Real.exp (-δ i) - 1 : ℝ) : ℂ)‖ₑ) l (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto _).comp (hc.sub_const 1)).eNorm
    simpa using ENNReal.Tendsto.mul_const this (.inr hJX)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h1.add hc0) (fun _ ↦ zero_le) fun i ↦ ?_
  have hdec : (j i).toContinuousLinearMap ∘L exp (-(B i + (δ i : ℂ) • (1 : K i →L[ℂ] K i))) ∘L
      adjoint (j i).toContinuousLinearMap - D₀ =
      ((Real.exp (-δ i) : ℝ) : ℂ) • (D i - D₀) + ((Real.exp (-δ i) - 1 : ℝ) : ℂ) • D₀ := by
    rw [he, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    push_cast
    rw [smul_sub, sub_smul, one_smul]
    abel
  change N ((j i).toContinuousLinearMap ∘L exp (-(B i + (δ i : ℂ) • (1 : K i →L[ℂ] K i))) ∘L
    adjoint (j i).toContinuousLinearMap - D₀) ≤ _
  rw [hdec]
  refine (hadd _ _).trans (add_le_add ?_ (hsmul _ _).le)
  rw [hsmul]
  exact (mul_le_mul_left (hc1 i) _).trans_eq (one_mul _)

end ContinuousLinearMap
