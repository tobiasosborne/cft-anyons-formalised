/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LimitNet
import CftAnyons.ForMathlib.CfcIsometryComp
import CftAnyons.Results.Limits.HeatFunctions
import CftAnyons.Results.Limits.RecoverableCommutant.Stages
import CftAnyons.Results.Nets.HeatSeparability

/-! # The recoverable operators are the commutant of the weak limit points of the commutant -/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- The map `V_i = j_i† J` from the limit space to stage `i`. -/
private noncomputable def toStage (P : HeatLimit l K G 𝓗) (i : ι) : 𝓗 →L[ℂ] K i :=
  ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap ∘L P.limitEmb.toContinuousLinearMap

private theorem norm_toStage_le (P : HeatLimit l K G 𝓗) (i : ι) (ξ : 𝓗) : ‖toStage P i ξ‖ ≤ ‖ξ‖ :=
  ((P.emb i).norm_adjoint_toContinuousLinearMap_apply_le _).trans_eq (P.limitEmb.norm_map ξ)

/-- Weak limits in terms of the maps `V_i`. -/
private theorem hasWeakLimit_comap_iff (P : HeatLimit l K G 𝓗) {l' : Filter ι} (hl' : l' ≤ l)
    {C : ∀ i, K i →L[ℂ] K i} {c : 𝓗 →L[ℂ] 𝓗} : (P.comap id hl').HasWeakLimit C c ↔
      ∀ ξ η : 𝓗, Tendsto (fun i ↦ ⟪toStage P i η, C i (toStage P i ξ)⟫_ℂ) l' (𝓝 ⟪η, c ξ⟫_ℂ) := by
  simp only [toStage, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- Step ⟨2⟩2 of ⟨1⟩1: convergence of outputs in terms of the maps `V_i`. -/
private theorem tendsto_output_iff (P : HeatLimit l K G 𝓗) (T : ∀ i, K i →L[ℂ] K i)
    (d : 𝓗 →L[ℂ] 𝓗) (ξ : 𝓗) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ‖(P.emb i).toContinuousLinearMap (T i
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ))) - P.limitEmb.toContinuousLinearMap (d ξ)‖ < ε) ↔
      Tendsto (fun i ↦ ‖T i (toStage P i ξ) - toStage P i (d ξ)‖) l (𝓝 0) := by
  let e (i : ι) : G := (P.emb i).toContinuousLinearMap (T i
    (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
      (P.limitEmb.toContinuousLinearMap ξ))) - P.limitEmb.toContinuousLinearMap (d ξ)
  have he : (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ‖e i‖ < ε) ↔ Tendsto (fun i ↦ ‖e i‖) l (𝓝 0) := by
    simp only [Metric.tendsto_nhds, dist_zero_right, norm_norm, gt_iff_lt]
  refine he.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) h
    have h1 : T i (toStage P i ξ) - toStage P i (d ξ) =
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (e i) := by
      rw [map_sub]
      congr 1
      exact congr($((P.emb i).adjoint_comp_self.symm) (T i (toStage P i ξ)))
    rw [h1]
    exact (P.emb i).norm_adjoint_toContinuousLinearMap_apply_le _
  · have hp := tendsto_iff_norm_sub_tendsto_zero.mp (P.tendsto_proj (d ξ))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using h.add hp)
    have h1 : e i = P.emb i (T i (toStage P i ξ) - toStage P i (d ξ)) +
        (P.emb i (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap (P.limitEmb (d ξ))) -
          P.limitEmb (d ξ)) := by
      rw [map_sub]
      exact (sub_add_sub_cancel _ _ _).symm
    rw [h1]
    exact (norm_add_le _ _).trans_eq (congrArg (· + _) ((P.emb i).norm_map _))

/-- An operator on the limit space is a full output limit of operators from the stage algebras `M i`
if and only if it commutes with every weak limit point of contractions from their commutants.
`module: recoverable-commutant.main` -/
theorem HeatLimit.exists_fullOutput_iff_forall_commute (P : HeatLimit l K G 𝓗)
    (M : ∀ i, StarSubalgebra ℂ (K i →L[ℂ] K i)) (b : 𝓗 →L[ℂ] 𝓗) :
    (∃ B : ∀ i, K i →L[ℂ] K i, (∀ i, B i ∈ M i) ∧ P.FullOutput (fun _ : Unit ↦ B) (fun _ ↦ b)) ↔
      ∀ (l' : Filter ι) [l'.NeBot] (hl' : l' ≤ l) (C : ∀ i, K i →L[ℂ] K i) (c : 𝓗 →L[ℂ] 𝓗),
        (∀ i, C i ∈ Set.centralizer (M i : Set (K i →L[ℂ] K i)) ∧ ‖C i‖ ≤ 1) →
        (P.comap id hl').HasWeakLimit C c → Commute c b := by
  have := separableSpace_of_extendedTraceNorm_ne_top P.limitHeat_nonneg P.limitHeat_injective
    P.extendedTraceNorm_limitHeat_ne_top
  constructor
  · -- step ⟨1⟩2
    rintro ⟨B, hBM, hB⟩ l' _ hl' C c hC hc
    rw [hasWeakLimit_comap_iff] at hc
    have h1 (ξ : 𝓗) := ((tendsto_output_iff P B b ξ).mp fun ε hε ↦
      (hB.tendsto ξ ε hε).mono fun _ h ↦ h ()).mono_left hl'
    have h2 (ξ : 𝓗) := ((tendsto_output_iff P (fun i ↦ ContinuousLinearMap.adjoint (B i))
      (ContinuousLinearMap.adjoint b) ξ).mp fun ε hε ↦
        (hB.tendsto_adjoint ξ ε hε).mono fun _ h ↦ h ()).mono_left hl'
    ext ξ
    refine ext_inner_left ℂ fun η ↦ ?_
    have hlim := (hc (b ξ) η).sub (hc ξ (ContinuousLinearMap.adjoint b η))
    rw [ContinuousLinearMap.adjoint_inner_left] at hlim
    refine sub_eq_zero.mp (tendsto_nhds_unique hlim (squeeze_zero_norm (fun i ↦ ?_)
      (by simpa using ((h1 ξ).const_mul ‖η‖).add ((h2 η).mul_const ‖ξ‖))))
    have hcomm : B i (C i (toStage P i ξ)) = C i (B i (toStage P i ξ)) :=
      congr($((hC i).1 _ (hBM i)) (toStage P i ξ))
    have h3 : ⟪toStage P i η, C i (toStage P i (b ξ))⟫_ℂ -
        ⟪toStage P i (ContinuousLinearMap.adjoint b η), C i (toStage P i ξ)⟫_ℂ =
        ⟪ContinuousLinearMap.adjoint (B i) (toStage P i η) -
          toStage P i (ContinuousLinearMap.adjoint b η), C i (toStage P i ξ)⟫_ℂ -
        ⟪toStage P i η, C i (B i (toStage P i ξ) - toStage P i (b ξ))⟫_ℂ := by
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hcomm, map_sub, inner_sub_right]
      abel
    rw [h3, add_comm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((C i).le_of_opNorm_le_of_le (hC i).2 (norm_toStage_le P i ξ)).trans_eq (one_mul _))
        (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul (norm_toStage_le P i η)
        (((C i).le_of_opNorm_le (hC i).2 _).trans_eq (one_mul _)) (norm_nonneg _) (norm_nonneg _))
  · -- step ⟨1⟩12
    intro h
    obtain ⟨B, hBM, ⟨R, hR⟩, hB⟩ := exists_mem_tendsto_of_commute_weakLimits (norm_toStage_le P)
      fun l' _ hl' C c hC hc ↦ h l' hl' C c hC ((hasWeakLimit_comap_iff P hl').mpr hc)
    refine ⟨B, hBM, ⟨max R ‖b‖, fun _ i ↦ (hR i).trans (le_max_left _ _), fun _ ↦
      le_max_right _ _⟩, fun ξ ↦ (Set.finite_range _).totallyBounded, fun ξ ↦
      (Set.finite_range _).totallyBounded, fun ξ ε hε ↦ ?_, fun ξ ε hε ↦ ?_⟩
    · exact ((tendsto_output_iff P B b ξ).mpr (hB ξ).1 ε hε).mono fun _ hi _ ↦ hi
    · exact ((tendsto_output_iff P (fun i ↦ ContinuousLinearMap.adjoint (B i))
        (ContinuousLinearMap.adjoint b) ξ).mpr (hB ξ).2 ε hε).mono fun _ hi _ ↦ hi

end CftAnyons
