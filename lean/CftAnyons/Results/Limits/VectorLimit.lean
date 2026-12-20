/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StageComparison
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The limit of vectors along a tower of isometries

Module `vector-limit`. Hilbert spaces `K k` with isometries `V k : K k → K (k + 1)` are embedded
compatibly into a Hilbert space `G` by isometries `j k`. Comparison maps `Λ k : 𝓗 → K k` with
increasing initial projections `P k → 1` intertwine the `V k` up to a summable error. Then
`j k ∘ Λ k` converges strongly to an isometry `J : 𝓗 → G`, and in norm on the range of every `P m`,
at the rate of the tail of the errors. `J` need not be onto.

## Main results

* `CftAnyons.exists_isometry_tendsto_of_summable_comparison`: the limit for unbundled data.
* `CftAnyons.StageTower.exists_isometry_tendsto`: the limit for a stage tower.
-/

@[expose] public section

open Filter Topology
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  [∀ k, CompleteSpace (K k)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

omit [CompleteSpace 𝓗] in
/-- Increasing projections absorb all earlier ones. -/
private theorem comp_eq_of_le {P : ℕ → 𝓗 →L[ℂ] 𝓗} (hP : ∀ k, IsIdempotentElem (P k))
    (hmono : ∀ k, P (k + 1) ∘L P k = P k) {m k : ℕ} (hmk : m ≤ k) : P k ∘L P m = P m := by
  induction k, hmk using Nat.le_induction with
  | base => exact hP m
  | succ k _ ih => rw [← ih, ← ContinuousLinearMap.comp_assoc, hmono]

/-- An operator whose initial operator is a projection `P` has the norms of `P`. -/
private theorem norm_apply_eq_of_adjoint_comp_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Λ : 𝓗 →L[ℂ] E} {P : 𝓗 →L[ℂ] 𝓗}
    (hP : IsStarProjection P) (hΛ : Λ† ∘L Λ = P) (ξ : 𝓗) : ‖Λ ξ‖ = ‖P ξ‖ := by
  have h : P† ∘L P = P := by
    rw [hP.isSelfAdjoint.adjoint_eq]
    exact hP.isIdempotentElem
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Λ.apply_norm_sq_eq_inner_adjoint_right,
    P.apply_norm_sq_eq_inner_adjoint_right, hΛ, h]

omit [CompleteSpace G] [CompleteSpace 𝓗] in
/-- Contractions `A k` with `A k (y m)` Cauchy for every `m` are Cauchy at the limit of `y`. -/
private theorem cauchySeq_apply_of_tendsto {A : ℕ → 𝓗 →L[ℂ] G} (hA : ∀ k ξ, ‖A k ξ‖ ≤ ‖ξ‖)
    {y : ℕ → 𝓗} {ξ : 𝓗} (hy : Tendsto y atTop (𝓝 ξ)) (h : ∀ m, CauchySeq fun k ↦ A k (y m)) :
    CauchySeq fun k ↦ A k ξ := by
  refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 hy (ε / 3) (by positivity)).imp fun _ h ↦ h _ le_rfl
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (h m) (ε / 3) (by positivity)
  have hd (k) : dist (A k (y m)) (A k ξ) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (hA k _).trans_lt (by rwa [← dist_eq_norm])
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := dist_triangle4 (A n ξ) (A n (y m)) (A N (y m)) (A N ξ)
  have h2 := hd n
  rw [dist_comm] at h2
  linarith [hd N, hN n hn]

/-- Summable vector comparisons along a tower of isometries have a strong limit, which is an
isometry. On the range of `P m` the convergence is in norm, at the rate of the tail of the errors.
`module: vector-limit.isometry` -/
theorem exists_isometry_tendsto_of_summable_comparison
    (V : ∀ k, K k →ₗᵢ[ℂ] K (k + 1)) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (V k ψ) = j k ψ)
    (Λ : ∀ k, 𝓗 →L[ℂ] K k) (P : ℕ → 𝓗 →L[ℂ] 𝓗)
    (hP : ∀ k, IsStarProjection (P k)) (hΛ : ∀ k, (Λ k)† ∘L Λ k = P k)
    (hmono : ∀ k, P (k + 1) ∘L P k = P k)
    (hlim : ∀ ξ, Tendsto (fun k ↦ P k ξ) atTop (𝓝 ξ))
    (hsum : Summable fun k ↦ ‖(V k).toContinuousLinearMap ∘L Λ k - Λ (k + 1) ∘L P k‖) :
    ∃ J : 𝓗 →ₗᵢ[ℂ] G, (∀ ξ, Tendsto (fun k ↦ j k (Λ k ξ)) atTop (𝓝 (J ξ))) ∧
      ∀ m k, m ≤ k →
        ‖(j k).toContinuousLinearMap ∘L Λ k ∘L P m - J.toContinuousLinearMap ∘L P m‖ ≤
          ∑' i, ‖(V (k + i)).toContinuousLinearMap ∘L Λ (k + i) - Λ (k + i + 1) ∘L P (k + i)‖ := by
  set δ : ℕ → ℝ := fun k ↦ ‖(V k).toContinuousLinearMap ∘L Λ k - Λ (k + 1) ∘L P k‖
  let A (k : ℕ) : 𝓗 →L[ℂ] G := (j k).toContinuousLinearMap ∘L Λ k
  have hPle (k ξ) : ‖P k ξ‖ ≤ ‖ξ‖ := by simpa using (P k).le_of_opNorm_le (hP k).norm_le ξ
  have hA (k ξ) : ‖A k ξ‖ = ‖P k ξ‖ :=
    ((j k).norm_map _).trans (norm_apply_eq_of_adjoint_comp_self (hP k) (hΛ k) ξ)
  have hstep {m k : ℕ} (hmk : m ≤ k) (ξ) :
      dist (A k (P m ξ)) (A (k + 1) (P m ξ)) ≤ δ k * ‖ξ‖ := by
    have h1 : P k (P m ξ) = P m ξ :=
      DFunLike.congr_fun (comp_eq_of_le (fun k ↦ (hP k).isIdempotentElem) hmono hmk) ξ
    have h2 : A k (P m ξ) - A (k + 1) (P m ξ) =
        j (k + 1) (((V k).toContinuousLinearMap ∘L Λ k - Λ (k + 1) ∘L P k) (P m ξ)) := by
      simp [A, hj, h1]
    rw [dist_eq_norm, h2, LinearIsometry.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hPle m ξ) (norm_nonneg _))
  have hsum' (k : ℕ) (ξ : 𝓗) : Summable fun i ↦ δ (k + i) * ‖ξ‖ :=
    (hsum.comp_injective (add_right_injective k)).mul_right _
  have hcauchy (ξ) : CauchySeq fun k ↦ A k ξ := by
    refine cauchySeq_apply_of_tendsto (fun k η ↦ (hA k η).trans_le (hPle k η)) (hlim ξ) fun m ↦ ?_
    refine (cauchySeq_shift m).1 ?_
    simpa only [add_comm] using cauchySeq_of_dist_le_of_summable (f := fun n ↦ A (m + n) (P m ξ))
      _ (fun n ↦ hstep (Nat.le_add_right m n) ξ) (hsum' m ξ)
  choose J hJ using fun ξ ↦ cauchySeq_tendsto_of_complete (hcauchy ξ)
  let J' : 𝓗 →ₗᵢ[ℂ] G :=
    { toLinearMap := linearMapOfTendsto J (fun k ↦ (A k : 𝓗 →ₗ[ℂ] G)) (tendsto_pi_nhds.2 hJ)
      norm_map' := fun ξ ↦
        tendsto_nhds_unique (hJ ξ).norm (by simpa only [hA] using (hlim ξ).norm) }
  refine ⟨J', hJ, fun m k hmk ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun _ ↦ norm_nonneg _) fun ξ ↦ ?_
  have h := dist_le_tsum_of_dist_le_of_tendsto₀ (f := fun n ↦ A (k + n) (P m ξ)) _
    (fun n ↦ hstep (hmk.trans (Nat.le_add_right k n)) ξ) (hsum' k ξ)
    ((hJ (P m ξ)).comp (tendsto_add_atTop_nat k |>.congr fun n ↦ add_comm n k))
  rw [tsum_mul_right, dist_eq_norm] at h
  exact h

/-- The comparison maps of a stage tower, embedded compatibly into a Hilbert space `G`, have a
strong limit, which is an isometry. On the range of an initial projection the convergence is in
norm, at the rate of the tail of the errors. `module: vector-limit.tower` -/
theorem StageTower.exists_isometry_tendsto (T : StageTower K 𝓗) (j : ∀ k, K k →ₗᵢ[ℂ] G)
    (hj : ∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ) :
    ∃ J : 𝓗 →ₗᵢ[ℂ] G, (∀ ξ, Tendsto (fun k ↦ j k (T.Λ k ξ)) atTop (𝓝 (J ξ))) ∧
      ∀ m k, m ≤ k →
        ‖(j k).toContinuousLinearMap ∘L T.Λ k ∘L ((T.Λ m)† ∘L T.Λ m) -
            J.toContinuousLinearMap ∘L ((T.Λ m)† ∘L T.Λ m)‖ ≤
          ∑' i, ‖(T.V (k + i)).toContinuousLinearMap ∘L T.Λ (k + i) -
            T.Λ (k + i + 1) ∘L ((T.Λ (k + i))† ∘L T.Λ (k + i))‖ := by
  refine exists_isometry_tendsto_of_summable_comparison T.V j hj T.Λ (fun k ↦ (T.Λ k)† ∘L T.Λ k)
    (fun k ↦ ⟨?_, ?_⟩) (fun _ ↦ rfl) (fun k ↦ T.proj_comp_proj_of_le k.le_succ)
    T.tendsto_adjoint_comp_self T.summable_norm_sub
  · exact T.proj_comp_proj_of_le le_rfl
  · exact (ContinuousLinearMap.isPositive_adjoint_comp_self (T.Λ k)).isSelfAdjoint

end CftAnyons
