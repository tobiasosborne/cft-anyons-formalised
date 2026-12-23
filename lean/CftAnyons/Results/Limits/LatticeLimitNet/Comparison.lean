/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LimitNet
public import CftAnyons.Defs.TimeTranslate
import CftAnyons.Results.Limits.OutputWords

/-! # Full output limits and weak limits: uniqueness, comparison, and change of the heats

Full output limits along a proper filter are unique, they are weak limits, and they do not change
under perturbations that tend to zero in norm. Both notions of convergence see of a heat limit only
its isometries. So two heat limits with the same isometries have the same limit algebras.
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

namespace CftAnyons.HeatLimit

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {P P' : HeatLimit l K G 𝓗} {B C : ∀ i, K i →L[ℂ] K i} {b c : 𝓗 →L[ℂ] 𝓗}

/-- The embedded outputs of a family in full output convergence converge in norm.
Auxiliary to `module: lattice-limit-net.local`. -/
theorem FullOutput.tendsto_apply (h : P.FullOutput (fun _ : Unit ↦ B) (fun _ ↦ b)) (ξ : 𝓗) :
    Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap (B i
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ)))) l (𝓝 (P.limitEmb.toContinuousLinearMap (b ξ))) :=
  Metric.tendsto_nhds.2 fun ε hε ↦ (h.tendsto ξ ε hε).mono fun i hi ↦ by
    simpa only [dist_eq_norm] using hi ()

/-- Full output limits along a proper filter are unique.
Auxiliary to `module: lattice-limit-net.local`. -/
theorem FullOutput.unique [l.NeBot] (hb : P.FullOutput (fun _ : Unit ↦ B) (fun _ ↦ b))
    (hc : P.FullOutput (fun _ : Unit ↦ B) (fun _ ↦ c)) : b = c :=
  ContinuousLinearMap.ext fun ξ ↦ P.limitEmb.injective
    (tendsto_nhds_unique (hb.tendsto_apply ξ) (hc.tendsto_apply ξ))

/-- A full output limit is a weak limit. Auxiliary to `module: lattice-limit-net.weak`. -/
theorem FullOutput.hasWeakLimit (h : P.FullOutput (fun _ : Unit ↦ B) (fun _ ↦ b)) :
    P.HasWeakLimit B b := fun ξ η ↦ by
  have := (tendsto_const_nhds (x := P.limitEmb.toContinuousLinearMap η)).inner (𝕜 := ℂ)
    (h.tendsto_apply ξ)
  rwa [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.inner_map_map] at this

/-- A bounded family whose distance to a family in full output convergence tends to zero has the
same full output limit. Auxiliary to `module: lattice-limit-net.propagation`. -/
theorem FullOutput.of_tendsto_norm_sub (h : P.FullOutput (fun _ : Unit ↦ B) (fun _ ↦ b))
    {M : ℝ} (hC : ∀ i, ‖C i‖ ≤ M) (hBC : Tendsto (fun i ↦ ‖B i - C i‖) l (𝓝 0)) :
    P.FullOutput (fun _ : Unit ↦ C) (fun _ ↦ b) := by
  obtain ⟨N, hN, -⟩ := h.bound
  have key (D : ∀ i, K i →L[ℂ] K i) (hD : Tendsto (fun i ↦ ‖D i‖) l (𝓝 0)) (ξ : 𝓗) (ε : ℝ)
      (hε : 0 < ε) : ∀ᶠ i in l, ‖(P.emb i).toContinuousLinearMap (D i
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ)))‖ < ε := by
    have h0 := hD.mul_const ‖ξ‖
    rw [zero_mul] at h0
    filter_upwards [h0.eventually_lt_const hε] with i hi
    refine lt_of_le_of_lt ?_ hi
    rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
    refine (D i).le_opNorm_of_le ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (P.emb i).norm_toContinuousLinearMap_le
  have hD : P.FullOutput (fun (_ : Unit) i ↦ B i - C i) (fun _ ↦ 0) := {
    bound := ⟨max (N + M) 0, fun _ i ↦ ((norm_sub_le _ _).trans (add_le_add (hN () i) (hC i))).trans
      (le_max_left _ _), fun _ ↦ by simp⟩
    totallyBounded _ := (Set.finite_range _).totallyBounded
    totallyBounded_adjoint _ := (Set.finite_range _).totallyBounded
    tendsto ξ ε hε := by simpa using key _ hBC ξ ε hε
    tendsto_adjoint ξ ε hε := by
      simpa using key (fun i ↦ ContinuousLinearMap.adjoint (B i - C i))
        (by simpa only [LinearIsometryEquiv.norm_map] using hBC) ξ ε hε }
  simpa using h.sub hD

/-- Full output convergence depends on a heat limit only through its isometries.
Auxiliary to `module: lattice-limit-net.main`. -/
theorem fullOutput_congr (hj : P.emb = P'.emb) (hJ : P.limitEmb = P'.limitEmb) {Θ : Type*}
    {B : Θ → ∀ i, K i →L[ℂ] K i} {b : Θ → 𝓗 →L[ℂ] 𝓗} :
    P.FullOutput B b ↔ P'.FullOutput B b := by
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩
  · exact ⟨h1, h2, h3, by rwa [← hj, ← hJ], by rwa [← hj, ← hJ]⟩
  · exact ⟨h1, h2, h3, by rwa [hj, hJ], by rwa [hj, hJ]⟩

/-- Weak limits depend on a heat limit only through its isometries.
Auxiliary to `module: lattice-limit-net.main`. -/
theorem hasWeakLimit_congr (hj : P.emb = P'.emb) (hJ : P.limitEmb = P'.limitEmb) :
    P.HasWeakLimit B b ↔ P'.HasWeakLimit B b := by
  rw [HasWeakLimit, HasWeakLimit, hj, hJ]

variable {X : Type*} [TopologicalSpace X] {𝓐 : ∀ i, Set X → StarSubalgebra ℂ (K i →L[ℂ] K i)}

/-- Heat limits with the same isometries have the same limit algebras.
Auxiliary to `module: lattice-limit-net.main`. -/
theorem limitNet_congr (hj : P.emb = P'.emb) (hJ : P.limitEmb = P'.limitEmb) :
    P.limitNet 𝓐 = P'.limitNet 𝓐 := by
  have h (U : Set X) : P.localLimits 𝓐 U = P'.localLimits 𝓐 U := by
    simp only [localLimits, fullOutput_congr hj hJ]
  ext U : 1
  simp only [limitNet, h]

/-- Whether a heat limit captures the weak limits depends only on its isometries.
Auxiliary to `module: lattice-limit-net.main`. -/
theorem CapturesWeakLimits.congr (hP : P.CapturesWeakLimits 𝓐) (hj : P.emb = P'.emb)
    (hJ : P.limitEmb = P'.limitEmb) : P'.CapturesWeakLimits 𝓐 := by
  intro O U hO hU hc hOU l' _ hl' B b hB hb
  obtain ⟨C, hC, h⟩ := hP O U hO hU hc hOU l' hl' B b hB
    ((hasWeakLimit_congr (P := P.comap id hl') (P' := P'.comap id hl') hj hJ).2 hb)
  exact ⟨C, hC, (fullOutput_congr hj hJ).1 h⟩

end CftAnyons.HeatLimit
