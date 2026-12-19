/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExtendedTraceNorm
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Heat limits -/

@[expose] public section

open scoped ENNReal InnerProductSpace Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- A heat limit at one fixed temperature: finite-dimensional heats `X_i` on spaces `K i`
and a limit heat `X` on `𝓗`, compared in one Hilbert space `G` by isometries `j i` and `J`,
with convergence in the extended trace norm along the filter `l`. No relation between the
ranges of `j i` and `J` is assumed, and no hypothesis is made on the filter.
`db: heat-limit` -/
structure HeatLimit {ι : Type*} (l : Filter ι) (K : ι → Type*)
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    [∀ i, FiniteDimensional ℂ (K i)]
    (G 𝓗 : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] where
  /-- The finite-stage heats `X_i`. -/
  heat : ∀ i, K i →L[ℂ] K i
  /-- Each finite-stage heat is positive in the Loewner order. -/
  heat_nonneg : ∀ i, 0 ≤ heat i
  /-- Each finite-stage heat is at most the identity in the Loewner order. -/
  heat_le_one : ∀ i, heat i ≤ 1
  /-- Each finite-stage heat is injective. -/
  heat_injective : ∀ i, Function.Injective (heat i)
  /-- The limit heat `X`. -/
  limitHeat : 𝓗 →L[ℂ] 𝓗
  /-- The limit heat is positive in the Loewner order. -/
  limitHeat_nonneg : 0 ≤ limitHeat
  /-- The limit heat is at most the identity in the Loewner order. -/
  limitHeat_le_one : limitHeat ≤ 1
  /-- The limit heat is injective. -/
  limitHeat_injective : Function.Injective limitHeat
  /-- The finite-stage comparison isometries `j_i` into `G`. -/
  emb : ∀ i, K i →ₗᵢ[ℂ] G
  /-- The limit comparison isometry `J` into `G`. -/
  limitEmb : 𝓗 →ₗᵢ[ℂ] G
  /-- The limit heat has finite extended trace norm. -/
  extendedTraceNorm_limitHeat_ne_top : extendedTraceNorm limitHeat ≠ ⊤
  /-- The embedded heats converge to the embedded limit heat in extended trace norm. -/
  tendsto_extendedTraceNorm :
    Filter.Tendsto (fun i ↦ extendedTraceNorm
      ((emb i).toContinuousLinearMap ∘L heat i ∘L
          ContinuousLinearMap.adjoint (emb i).toContinuousLinearMap -
        limitEmb.toContinuousLinearMap ∘L limitHeat ∘L
          ContinuousLinearMap.adjoint limitEmb.toContinuousLinearMap)) l (nhds 0)

private theorem heatLimit_eNorm_eq_ofReal_norm {E : Type*} [SeminormedAddCommGroup E]
    (x : E) : ‖x‖ₑ = ENNReal.ofReal ‖x‖ := by
  rw [show ‖x‖ₑ = (‖x‖₊ : ℝ≥0∞) from rfl, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]

private theorem extendedTraceNorm_le_finrank_mul_of_finite {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (X : E →L[ℂ] E) :
    extendedTraceNorm X ≤ (Module.finrank ℂ E : ℝ≥0∞) * ‖X‖ₑ := by
  apply iSup_le
  intro n
  apply iSup_le
  intro e
  apply iSup_le
  intro f
  apply iSup_le
  intro he
  apply iSup_le
  intro hf
  have hnle : n ≤ Module.finrank ℂ E := by
    have h := he.linearIndependent.fintype_card_le_finrank
    simpa using h
  have hterm : ∀ k, ‖⟪f k, X (e k)⟫_ℂ‖ₑ ≤ ‖X‖ₑ := by
    intro k
    rw [heatLimit_eNorm_eq_ofReal_norm, heatLimit_eNorm_eq_ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖⟪f k, X (e k)⟫_ℂ‖ ≤ ‖f k‖ * ‖X (e k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖X‖ := by
        rw [hf.norm_eq_one k, one_mul]
        calc ‖X (e k)‖ ≤ ‖X‖ * ‖e k‖ := X.le_opNorm _
          _ = ‖X‖ := by rw [he.norm_eq_one k, mul_one]
  calc (∑ k, ‖⟪f k, X (e k)⟫_ℂ‖ₑ) ≤ ∑ _k : Fin n, ‖X‖ₑ :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ≥0∞) * ‖X‖ₑ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (Module.finrank ℂ E : ℝ≥0∞) * ‖X‖ₑ := by
      gcongr

/-- The constant family on a finite-dimensional space is a heat limit along any filter,
with limit heat itself and identity comparisons. `db: heat-limit` -/
theorem HeatLimit.exists_const {ι : Type*} (l : Filter ι) {𝓗 : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [FiniteDimensional ℂ 𝓗]
    (X : 𝓗 →L[ℂ] 𝓗) (h0 : 0 ≤ X) (h1 : X ≤ 1) (hinj : Function.Injective X) :
    ∃ P : HeatLimit l (fun _ : ι ↦ 𝓗) 𝓗 𝓗, P.limitHeat = X ∧ (∀ i, P.heat i = X) ∧
      (∀ i, P.emb i = LinearIsometry.id) ∧ P.limitEmb = LinearIsometry.id := by
  have hz : extendedTraceNorm (0 : 𝓗 →L[ℂ] 𝓗) = 0 := by
    refine le_antisymm ?_ bot_le
    simpa using extendedTraceNorm_le_finrank_mul_of_finite (0 : 𝓗 →L[ℂ] 𝓗)
  refine ⟨⟨fun _ ↦ X, fun _ ↦ h0, fun _ ↦ h1, fun _ ↦ hinj, X, h0, h1, hinj,
    fun _ ↦ LinearIsometry.id, LinearIsometry.id, ?_, ?_⟩,
    rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩
  · refine ne_top_of_le_ne_top ?_ (extendedTraceNorm_le_finrank_mul_of_finite X)
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_of_lt eNorm_lt_top)
  · simp only [LinearIsometry.id_toContinuousLinearMap, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, sub_self, hz]
    exact tendsto_const_nhds

end CftAnyons
