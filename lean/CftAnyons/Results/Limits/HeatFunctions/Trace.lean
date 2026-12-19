/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Results.Limits.ExtendedTraceNorm
public import CftAnyons.Results.Limits.TraceInBases

/-! # Operator-norm and trace consequences of a heat limit

The extended trace norm dominates the operator norm, so the embedded heats of
a heat limit converge in operator norm. The triangle inequality for the
extended trace norm, its invariance under isometries and its identification
with the trace in finite dimension give the convergence of the traces.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- In a heat limit, the embedded heats converge to the embedded limit heat in
operator norm, and the traces of the finite-stage heats converge to the
extended trace norm of the limit heat. `module: heat-functions.consequences` -/
theorem HeatLimit.tendsto_heat_and_trace (P : HeatLimit l K G 𝓗) :
    Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap ∘L P.heat i ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) l
      (𝓝 (P.limitEmb.toContinuousLinearMap ∘L P.limitHeat ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap)) ∧
    Tendsto (fun i ↦ (LinearMap.trace ℂ (K i) (P.heat i : K i →ₗ[ℂ] K i)).re) l
      (𝓝 (extendedTraceNorm P.limitHeat).toReal) := by
  set Y : ι → G →L[ℂ] G := fun i ↦ (P.emb i).toContinuousLinearMap ∘L P.heat i ∘L
    ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap with hYdef
  set Y₀ : G →L[ℂ] G := P.limitEmb.toContinuousLinearMap ∘L P.limitHeat ∘L
    ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap with hY₀def
  have htend : Tendsto (fun i ↦ extendedTraceNorm (Y i - Y₀)) l (𝓝 0) := by
    simpa only [hYdef, hY₀def] using P.tendsto_extendedTraceNorm
  have hnorm : Tendsto (fun i ↦ ‖Y i - Y₀‖) l (𝓝 0) := by
    have htoReal : Tendsto (fun i ↦ (extendedTraceNorm (Y i - Y₀)).toReal) l (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend
      rw [ENNReal.toReal_zero] at h
      exact h
    have hfin : ∀ᶠ i in l, extendedTraceNorm (Y i - Y₀) ≠ ⊤ := by
      have h1 : Set.Iio (1 : ℝ≥0∞) ∈ 𝓝 (0 : ℝ≥0∞) := Iio_mem_nhds one_pos
      filter_upwards [htend h1] with i hi
      exact ne_top_of_lt hi
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (hfin.mono fun i hi ↦ ?_) htoReal
    have hle := (extendedTraceNorm_isNorm (0 : G →L[ℂ] G) (Y i - Y₀) 0).1
    rw [eNorm_eq_ofReal_norm] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hi).mp hle
  have hYi : ∀ i, extendedTraceNorm (Y i) =
      ENNReal.ofReal (LinearMap.trace ℂ (K i) (P.heat i : K i →ₗ[ℂ] K i)).re := by
    intro i
    rw [extendedTraceNorm_isometry_comp (P.heat i) (P.emb i) (P.emb i)]
    exact (extendedTraceNorm_eq_trace (P.heat i) (P.heat_nonneg i)).1
  have hnn : ∀ i, 0 ≤ (LinearMap.trace ℂ (K i) (P.heat i : K i →ₗ[ℂ] K i)).re :=
    fun i ↦ (extendedTraceNorm_eq_trace (P.heat i) (P.heat_nonneg i)).2.1
  have hY₀ : extendedTraceNorm Y₀ =
      ENNReal.ofReal (extendedTraceNorm P.limitHeat).toReal := by
    rw [extendedTraceNorm_isometry_comp P.limitHeat P.limitEmb P.limitEmb,
      ENNReal.ofReal_toReal P.extendedTraceNorm_limitHeat_ne_top]
  have hneg : ∀ i, extendedTraceNorm (Y₀ - Y i) = extendedTraceNorm (Y i - Y₀) := by
    intro i
    have h := (extendedTraceNorm_isNorm (0 : G →L[ℂ] G) (Y i - Y₀) (-1)).2.2.1
    have hsmul : (-1 : ℂ) • (Y i - Y₀) = Y₀ - Y i := by
      simp only [neg_smul, one_smul, neg_sub]
    rw [hsmul] at h
    have hnorm1 : ‖(-1 : ℂ)‖ₑ = 1 := by
      rw [eNorm_eq_ofReal_norm]
      simp
    rw [hnorm1, one_mul] at h
    exact h
  have htri : ∀ i, extendedTraceNorm (Y i) ≤
        extendedTraceNorm Y₀ + extendedTraceNorm (Y i - Y₀) ∧
      extendedTraceNorm Y₀ ≤
        extendedTraceNorm (Y i) + extendedTraceNorm (Y i - Y₀) := by
    intro i
    constructor
    · have h := (extendedTraceNorm_isNorm Y₀ (Y i - Y₀) 0).2.1
      rwa [show Y₀ + (Y i - Y₀) = Y i from add_sub_cancel Y₀ (Y i)] at h
    · have h := (extendedTraceNorm_isNorm (Y i) (Y₀ - Y i) 0).2.1
      rw [show Y i + (Y₀ - Y i) = Y₀ from add_sub_cancel (Y i) Y₀, hneg i] at h
      exact h
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hnorm, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : Set.Iio (ENNReal.ofReal ε) ∈ 𝓝 (0 : ℝ≥0∞) :=
    Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [htend hmem] with i hi
  rw [Set.mem_preimage, Set.mem_Iio] at hi
  rw [Real.dist_eq, abs_lt]
  obtain ⟨h1, h2⟩ := htri i
  rw [hYi i, hY₀] at h1 h2
  set a := (LinearMap.trace ℂ (K i) (P.heat i : K i →ₗ[ℂ] K i)).re with hadef
  set a₀ := (extendedTraceNorm P.limitHeat).toReal with ha₀def
  have ha₀ : 0 ≤ a₀ := ENNReal.toReal_nonneg
  have hlt1 : ENNReal.ofReal a < ENNReal.ofReal (a₀ + ε) := by
    refine lt_of_le_of_lt h1 ?_
    rw [ENNReal.ofReal_add ha₀ hε.le]
    exact ENNReal.add_lt_add_left (by simp) hi
  have hlt2 : ENNReal.ofReal a₀ < ENNReal.ofReal (a + ε) := by
    refine lt_of_le_of_lt h2 ?_
    rw [ENNReal.ofReal_add (hnn i) hε.le]
    exact ENNReal.add_lt_add_left (by simp) hi
  have h1' : a < a₀ + ε := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt1
  have h2' : a₀ < a + ε := (ENNReal.ofReal_lt_ofReal_iff (by linarith [hnn i])).mp hlt2
  constructor <;> linarith

end CftAnyons
