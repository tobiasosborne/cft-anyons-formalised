/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LimitNet
import CftAnyons.ForMathlib.DensePointwiseLimit
import CftAnyons.ForMathlib.SubseqClusterPoint
import CftAnyons.Results.Nets.HeatSeparability

/-! # A subsequence along which every weak limit point is a limit -/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

section Matrix

variable {ι : Type*} {l : Filter ι} {K : ι → Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- The operator on the limit space with the matrix elements of the operator `A` of stage `i`. -/
private noncomputable def pullback (P : HeatLimit l K G 𝓗) (i : ι) (A : K i →L[ℂ] K i) :
    𝓗 →L[ℂ] 𝓗 :=
  ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap ∘L
    (P.emb i).toContinuousLinearMap ∘L A ∘L
      ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap ∘L
        P.limitEmb.toContinuousLinearMap

private theorem hasWeakLimit_iff {P : HeatLimit l K G 𝓗} {B : ∀ i, K i →L[ℂ] K i}
    {b : 𝓗 →L[ℂ] 𝓗} : P.HasWeakLimit B b ↔
      ∀ ξ η : 𝓗, Tendsto (fun i ↦ ⟪η, pullback P i (B i) ξ⟫_ℂ) l (𝓝 ⟪η, b ξ⟫_ℂ) := by
  simp only [pullback, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

private theorem norm_adjoint_apply_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (j : E →ₗᵢ[ℂ] F) (v : F) :
    ‖ContinuousLinearMap.adjoint j.toContinuousLinearMap v‖ ≤ ‖v‖ := by
  simpa using (ContinuousLinearMap.adjoint j.toContinuousLinearMap).le_of_opNorm_le
    ((LinearIsometryEquiv.norm_map _ _).trans_le j.norm_toContinuousLinearMap_le) v

private theorem norm_pullback_le (P : HeatLimit l K G 𝓗) (i : ι) {A : K i →L[ℂ] K i}
    (hA : ‖A‖ ≤ 1) : ‖pullback P i A‖ ≤ 1 := by
  have hJ (ξ : 𝓗) : ‖P.limitEmb.toContinuousLinearMap ξ‖ = ‖ξ‖ := P.limitEmb.norm_map ξ
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
  refine (norm_adjoint_apply_le P.limitEmb _).trans ?_
  refine ((P.emb i).norm_map _).trans_le ?_
  exact A.le_of_opNorm_le_of_le hA
    ((norm_adjoint_apply_le (P.emb i) _).trans_eq (hJ ξ))

/-- Contractions converge weakly as soon as the matrix elements between the vectors of a dense set
converge (step ⟨2⟩5). -/
private theorem hasWeakLimit_of_dense {P : HeatLimit l K G 𝓗} {B : ∀ i, K i →L[ℂ] K i}
    (hB : ∀ i, ‖B i‖ ≤ 1) {b : 𝓗 →L[ℂ] 𝓗} {s : Set 𝓗} (hs : Dense s)
    (h : ∀ ξ ∈ s, ∀ η ∈ s, Tendsto (fun i ↦ ⟪η, pullback P i (B i) ξ⟫_ℂ) l (𝓝 ⟪η, b ξ⟫_ℂ)) :
    P.HasWeakLimit B b := by
  set D : ι → 𝓗 →L[ℂ] 𝓗 := fun i ↦ pullback P i (B i) - b
  have hD (i : ι) : ‖D i‖ ≤ 1 + ‖b‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (norm_pullback_le P i (hB i)) _)
  have key (ξ η : 𝓗) : Tendsto (fun i ↦ ⟪η, pullback P i (B i) ξ⟫_ℂ) l (𝓝 ⟪η, b ξ⟫_ℂ) ↔
      Tendsto (fun i ↦ ⟪η, D i ξ⟫_ℂ) l (𝓝 0) := by
    simp only [D, sub_apply, inner_sub_right]
    exact tendsto_sub_nhds_zero_iff.symm
  simp only [key] at h
  refine hasWeakLimit_iff.mpr fun ξ η ↦ (key ξ η).mpr ?_
  refine hs.tendsto_nhds_const_of_eventually_dist_le (f := fun i ξ ↦ ⟪η, D i ξ⟫_ℂ)
    (K := (1 + ‖b‖) * ‖η‖) (by positivity)
    (.of_forall fun i x x' ↦ ?_) (fun ξ hξ ↦ ?_) ξ
  · rw [dist_eq_norm, dist_eq_norm, ← inner_sub_right, ← map_sub, mul_comm (1 + ‖b‖), mul_assoc]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((D i).le_of_opNorm_le (hD i) _) (norm_nonneg _))
  · refine hs.tendsto_nhds_const_of_eventually_dist_le (f := fun i η ↦ ⟪η, D i ξ⟫_ℂ)
      (K := (1 + ‖b‖) * ‖ξ‖) (by positivity)
      (.of_forall fun i x x' ↦ ?_) (fun η hη ↦ h ξ hξ η hη) η
    rw [dist_eq_norm, dist_eq_norm, ← inner_sub_left, mul_comm]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((D i).le_of_opNorm_le (hD i) _) (norm_nonneg _))

end Matrix

/-- For countably many families of nonempty sets of contractions at the stages of a heat limit there
is one subsequence along which every weak limit point of every family is the weak limit of the whole
subsequence. `module: weak-limit-selection.subsequence` -/
theorem HeatLimit.exists_subseq_hasWeakLimit {K : ℕ → Type*} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)]
    {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    (P : HeatLimit atTop K G 𝓗) {κ : Type*} [Countable κ]
    (S : κ → ∀ n, Set (K n →L[ℂ] K n)) (hS : ∀ k n, (S k n).Nonempty)
    (hS1 : ∀ k n, ∀ A ∈ S k n, ‖A‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), ∀ (k : κ) (l' : Filter ℕ) [l'.NeBot] (hl' : l' ≤ atTop)
      (B : ∀ n, K (φ n) →L[ℂ] K (φ n)) (b : 𝓗 →L[ℂ] 𝓗), (∀ n, B n ∈ S k (φ n)) →
      (P.comap φ (hφ.tendsto_atTop.mono_left hl')).HasWeakLimit B b →
      ∃ C : ∀ n, K (φ n) →L[ℂ] K (φ n), (∀ n, C n ∈ S k (φ n)) ∧
        (P.comap φ hφ.tendsto_atTop).HasWeakLimit C b := by
  have := separableSpace_of_extendedTraceNorm_ne_top P.limitHeat_nonneg P.limitHeat_injective
    P.extendedTraceNorm_limitHeat_ne_top
  let x := TopologicalSpace.denseSeq 𝓗
  let F (n : ℕ) (A : K n →L[ℂ] K n) (p : ℕ × ℕ) : ℂ := ⟪x p.1, pullback P n A (x p.2)⟫_ℂ
  obtain ⟨φ, hφ, h⟩ := exists_strictMono_forall_frequently_exists_tendsto
    (A := fun k n ↦ F n '' S k n) fun k n ↦ (hS k n).image _
  refine ⟨φ, hφ, fun k l' _ hl' B b hB hb ↦ ?_⟩
  have hb' : Tendsto (fun n ↦ F (φ n) (B n)) l' (𝓝 fun p ↦ ⟪x p.1, b (x p.2)⟫_ℂ) :=
    tendsto_pi_nhds.mpr fun p ↦ hasWeakLimit_iff.mp hb _ _
  obtain ⟨y, hy, hyb⟩ := h k _ fun U hU ↦ ((hb'.eventually_mem hU).mono fun n hn ↦
    ⟨_, Set.mem_image_of_mem _ (hB n), hn⟩).frequently.filter_mono hl'
  choose C hC hCy using hy
  refine ⟨C, hC, hasWeakLimit_of_dense (fun n ↦ hS1 k _ _ (hC n))
    (TopologicalSpace.denseRange_denseSeq 𝓗) ?_⟩
  rintro _ ⟨q, rfl⟩ _ ⟨p, rfl⟩
  refine (tendsto_pi_nhds.mp hyb (p, q)).congr fun n ↦ ?_
  rw [← hCy]
  rfl

end CftAnyons
