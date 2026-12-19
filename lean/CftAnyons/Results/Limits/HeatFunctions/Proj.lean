/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CfcIsometryComp
public import CftAnyons.ForMathlib.ContinuousLinearMapBounds
public import CftAnyons.Results.Limits.HeatFunctions.Trace

/-! # Convergence of the finite-stage projections on the limit range

In a heat limit, `j_i j_i† J ξ → J ξ` for every vector `ξ` of the limit space:
on the range of the limit heat this is the operator-norm convergence of the
embedded heats, and the range of the limit heat is dense.
-/

@[expose] public section

open Filter Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- In a heat limit, `j_i j_i† J ξ → J ξ` along the filter for every `ξ`.
`module: heat-functions.identity` -/
theorem HeatLimit.tendsto_proj (P : HeatLimit l K G 𝓗) (ξ : 𝓗) :
    Tendsto (fun i ↦ P.emb i
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb ξ))) l
      (𝓝 (P.limitEmb ξ)) := by
  set Y : ι → G →L[ℂ] G := fun i ↦ (P.emb i).toContinuousLinearMap ∘L P.heat i ∘L
    ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap with hYdef
  set Y₀ : G →L[ℂ] G := P.limitEmb.toContinuousLinearMap ∘L P.limitHeat ∘L
    ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap with hY₀def
  have hnorm : Tendsto (fun i ↦ ‖Y i - Y₀‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (by
      simpa only [hYdef, hY₀def] using P.tendsto_heat_and_trace.1)
  have hpt : ∀ i (z : K i), ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
      ((P.emb i).toContinuousLinearMap z) = z := by
    intro i z
    have h := DFunLike.congr_fun (LinearIsometry.adjoint_comp_self (P.emb i)) z
    rwa [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
  have hptJ : ∀ z : 𝓗, ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap
      (P.limitEmb.toContinuousLinearMap z) = z := by
    intro z
    have h := DFunLike.congr_fun (LinearIsometry.adjoint_comp_self P.limitEmb) z
    rwa [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
  have hYi : ∀ i (w : G), (P.emb i).toContinuousLinearMap
      (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (Y i w)) = Y i w := by
    intro i w
    have hw : Y i w = (P.emb i).toContinuousLinearMap (P.heat i
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap w)) := by
      simp only [hYdef, ContinuousLinearMap.comp_apply]
    rw [hw, hpt]
  have hJX : ∀ η : 𝓗, P.limitEmb.toContinuousLinearMap (P.limitHeat η) =
      Y₀ (P.limitEmb.toContinuousLinearMap η) := by
    intro η
    simp only [hY₀def, ContinuousLinearMap.comp_apply, hptJ]
  have hbound2 : ∀ i (w : G), ‖(P.emb i).toContinuousLinearMap
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (Y₀ w)) - Y₀ w‖ ≤
      2 * ‖Y i - Y₀‖ * ‖w‖ := by
    intro i w
    have hid : (P.emb i).toContinuousLinearMap
          (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (Y₀ w)) - Y₀ w =
        (P.emb i).toContinuousLinearMap
          (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap ((Y₀ - Y i) w)) +
          (Y i - Y₀) w := by
      rw [sub_apply, map_sub, map_sub, hYi i w,
        sub_apply]
      abel
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    have hnormsub : ‖Y₀ - Y i‖ = ‖Y i - Y₀‖ := by
      rw [← neg_sub (Y i) Y₀, norm_neg]
    have e1 : ‖(P.emb i).toContinuousLinearMap
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap ((Y₀ - Y i) w))‖ ≤
        ‖Y i - Y₀‖ * ‖w‖ := by
      calc _ = ‖ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap ((Y₀ - Y i) w)‖ :=
            (P.emb i).norm_map _
        _ ≤ ‖(Y₀ - Y i) w‖ := (P.emb i).norm_adjoint_toContinuousLinearMap_apply_le _
        _ ≤ ‖Y i - Y₀‖ * ‖w‖ := hnormsub ▸ (Y₀ - Y i).le_opNorm w
    have e2 : ‖(Y i - Y₀) w‖ ≤ ‖Y i - Y₀‖ * ‖w‖ := (Y i - Y₀).le_opNorm w
    calc _ ≤ ‖Y i - Y₀‖ * ‖w‖ + ‖Y i - Y₀‖ * ‖w‖ := add_le_add e1 e2
      _ = 2 * ‖Y i - Y₀‖ * ‖w‖ := by ring
  have hd : DenseRange P.limitHeat :=
    (IsSelfAdjoint.of_nonneg P.limitHeat_nonneg).denseRange_of_injective
      P.limitHeat_injective
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη⟩ := Metric.denseRange_iff.mp hd ξ (ε / 4) (by positivity)
  rw [dist_eq_norm] at hη
  set c : ℝ := ‖η‖ + 1 with hcdef
  have hc : 0 < c := by positivity
  have hev : ∀ᶠ i in l, ‖Y i - Y₀‖ < ε / (4 * c) :=
    hnorm.eventually_lt_const (by positivity)
  filter_upwards [hev] with i hi
  simp only [← LinearIsometry.coe_toContinuousLinearMap, dist_eq_norm]
  have hsplit : (P.emb i).toContinuousLinearMap
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ)) -
        P.limitEmb.toContinuousLinearMap ξ =
      ((P.emb i).toContinuousLinearMap (ContinuousLinearMap.adjoint
          (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η))) -
        P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η)) +
      ((P.emb i).toContinuousLinearMap (ContinuousLinearMap.adjoint
          (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap (P.limitHeat η))) -
        P.limitEmb.toContinuousLinearMap (P.limitHeat η)) := by
    simp only [map_sub]
    abel
  rw [hsplit, hJX η]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  have b1 : ‖(P.emb i).toContinuousLinearMap (ContinuousLinearMap.adjoint
        (P.emb i).toContinuousLinearMap
        (P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η))) -
      P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η)‖ ≤
      2 * ‖ξ - P.limitHeat η‖ := by
    refine (norm_sub_le _ _).trans ?_
    have e1 : ‖(P.emb i).toContinuousLinearMap (ContinuousLinearMap.adjoint
        (P.emb i).toContinuousLinearMap
        (P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η)))‖ ≤
        ‖ξ - P.limitHeat η‖ := by
      calc _ = ‖ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
              (P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η))‖ :=
            (P.emb i).norm_map _
        _ ≤ ‖P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η)‖ :=
            (P.emb i).norm_adjoint_toContinuousLinearMap_apply_le _
        _ = ‖ξ - P.limitHeat η‖ := P.limitEmb.norm_map _
    have e2 : ‖P.limitEmb.toContinuousLinearMap (ξ - P.limitHeat η)‖ =
        ‖ξ - P.limitHeat η‖ := P.limitEmb.norm_map _
    rw [e2]
    linarith [e1]
  have b2 : ‖(P.emb i).toContinuousLinearMap (ContinuousLinearMap.adjoint
        (P.emb i).toContinuousLinearMap (Y₀ (P.limitEmb.toContinuousLinearMap η))) -
      Y₀ (P.limitEmb.toContinuousLinearMap η)‖ ≤ 2 * ‖Y i - Y₀‖ * ‖η‖ := by
    have h := hbound2 i (P.limitEmb.toContinuousLinearMap η)
    have hnormη : ‖P.limitEmb.toContinuousLinearMap η‖ = ‖η‖ := P.limitEmb.norm_map η
    rwa [hnormη] at h
  have hmul : 2 * ‖Y i - Y₀‖ * ‖η‖ ≤ ε / 2 := by
    have hηc : ‖η‖ ≤ c := by rw [hcdef]; linarith [norm_nonneg η]
    have step : ‖Y i - Y₀‖ * ‖η‖ ≤ (ε / (4 * c)) * c :=
      mul_le_mul hi.le hηc (norm_nonneg _) (by positivity)
    have hceq : (ε / (4 * c)) * c = ε / 4 := by field_simp
    have : 2 * ‖Y i - Y₀‖ * ‖η‖ = 2 * (‖Y i - Y₀‖ * ‖η‖) := by ring
    rw [this]
    linarith [step, hceq.le]
  have := add_le_add b1 b2
  refine lt_of_le_of_lt this ?_
  linarith [hη, hmul]

end CftAnyons
