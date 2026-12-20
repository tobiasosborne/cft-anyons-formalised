/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HasWeakLimit
public import CftAnyons.Defs.NoEscape
public import CftAnyons.Defs.ThermallyContinuous
public import CftAnyons.Results.Limits.HeatTrace
public import CftAnyons.Results.Limits.OutputFromBands
public import CftAnyons.Results.Limits.OutputWords
public import CftAnyons.Results.Limits.StripGeneratorCalculus
public import CftAnyons.Results.Limits.ThermalEscapeTest
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.TFAE

/-! # The thermal criterion for probes

For a bounded family of probes with a weak limit on a heat limit, four conditions are equivalent:
thermal continuity, no escape to high energy, full output convergence, and weak convergence of the
two squares.

Two of the equivalences and the passage from energy bands to full output are earlier results. This
file proves that full output convergence implies thermal continuity. The integrands of the thermal
defects converge uniformly for times in `[-1, 1]`, each of them is continuous, and each vanishes at
time zero. So one index close to the limit controls all later ones near time zero.
-/

@[expose] public section

open Filter Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

section Integrand

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {X : K →L[ℂ] K}

/-- The time translate by zero is the identity. -/
private theorem timeTranslate_zero (h0 : 0 ≤ X) (h1 : X ≤ 1) (hinj : Function.Injective X)
    (C : K →L[ℂ] K) : timeTranslate X 0 C = C := by
  obtain ⟨-, -, -, -, -, -, -, hU, hadd⟩ := stripGenerator_isSelfAdjoint X h0 h1 hinj
  have hone : stripUnitary X 0 = 1 := by
    have h := hadd 0 0
    rw [add_zero] at h
    calc stripUnitary X 0
        = star (stripUnitary X 0) * stripUnitary X 0 * stripUnitary X 0 := by
          rw [Unitary.star_mul_self_of_mem (hU 0).2.2, one_mul]
      _ = 1 := by rw [mul_assoc, ← h, Unitary.star_mul_self_of_mem (hU 0).2.2]
  rw [timeTranslate, neg_zero, hone]
  rfl

/-- On a finite-dimensional space the trace that the thermal defect averages is continuous in the
time. -/
private theorem continuous_trace_timeTranslate_sub (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (C : K →L[ℂ] K) :
    Continuous fun t : ℝ ↦ LinearMap.trace ℂ K ((X ∘L
      ContinuousLinearMap.adjoint (timeTranslate X t C - C) ∘L (timeTranslate X t C - C) :
        K →L[ℂ] K) : K →ₗ[ℂ] K) := by
  have hU : Continuous (stripUnitary X) :=
    continuous_clm_apply.mpr (continuous_stripUnitary_apply X h0 h1 hinj)
  have hV : Continuous fun t : ℝ ↦ timeTranslate X t C - C :=
    (hU.clm_comp (continuous_const.clm_comp (hU.comp continuous_neg))).sub continuous_const
  have hW := continuous_const (y := X).clm_comp
    ((ContinuousLinearMap.adjoint.continuous.comp hV).clm_comp hV)
  exact (LinearMap.continuous_of_finiteDimensional
    (LinearMap.trace ℂ K ∘ₗ ContinuousLinearMap.coeLM ℂ)).comp hW

/-- The thermal defect is at most a bound on the norm of the trace that it averages. -/
private theorem thermalDefect_le_of_norm_trace_le {C : K →L[ℂ] K} {δ m : ℝ} (hδ : 0 < δ)
    (h : ∀ t ∈ Set.Ioc (-δ) δ, ‖LinearMap.trace ℂ K ((X ∘L
      ContinuousLinearMap.adjoint (timeTranslate X t C - C) ∘L (timeTranslate X t C - C) :
        K →L[ℂ] K) : K →ₗ[ℂ] K)‖ ≤ m) : thermalDefect X δ C ≤ m := by
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ) (C := m)
    (f := fun t ↦ (LinearMap.trace ℂ K ((X ∘L
      ContinuousLinearMap.adjoint (timeTranslate X t C - C) ∘L (timeTranslate X t C - C) :
        K →L[ℂ] K) : K →ₗ[ℂ] K)).re) fun t ht ↦
      (Complex.abs_re_le_norm _).trans (h t (by rwa [Set.uIoc_of_le (by linarith)] at ht))
  rw [sub_neg_eq_add, abs_of_pos (by linarith), ← two_mul] at hint
  rw [thermalDefect, inv_mul_le_iff₀ (by positivity), mul_comm (2 * δ) m]
  exact (Real.le_norm_self _).trans hint

end Integrand

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- For a family in full output convergence, the traces that the thermal defects average converge
uniformly for times in `[-1, 1]`. -/
private theorem exists_tendsto_trace_timeTranslate_sub (P : HeatLimit l K G 𝓗)
    {C : ∀ i, K i →L[ℂ] K i} {c : 𝓗 →L[ℂ] 𝓗}
    (hC : P.FullOutput (Θ := Unit) (fun _ ↦ C) (fun _ ↦ c)) :
    ∃ φ : Set.Icc (-1 : ℝ) 1 → ℂ, ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ t : Set.Icc (-1 : ℝ) 1,
      ‖LinearMap.trace ℂ (K i) ((P.heat i ∘L
        ContinuousLinearMap.adjoint (timeTranslate (P.heat i) t (C i) - C i) ∘L
          (timeTranslate (P.heat i) t (C i) - C i) : K i →L[ℂ] K i) : K i →ₗ[ℂ] K i) -
        φ t‖ < η := by
  have hV := ((hC.timeTranslate 1).reindex fun t : Set.Icc (-1 : ℝ) 1 ↦ ((), t)).sub
    (hC.reindex fun _ ↦ ())
  have hW := (hV.adjoint.comp hV).reindex fun t ↦ (t, t)
  obtain ⟨_, u, -⟩ := exists_hilbertBasis ℂ 𝓗
  exact ⟨_, (P.tendsto_trace u _ _ hW).2⟩

/-- For a family in full output convergence, the thermal defects at every small time scale are
eventually small. -/
private theorem exists_eventually_thermalDefect_le (P : HeatLimit l K G 𝓗)
    {C : ∀ i, K i →L[ℂ] K i} {c : 𝓗 →L[ℂ] 𝓗}
    (hC : P.FullOutput (Θ := Unit) (fun _ ↦ C) (fun _ ↦ c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, ∀ᶠ i in l, thermalDefect (P.heat i) δ (C i) ≤ ε := by
  obtain rfl | _ := l.eq_or_neBot
  · exact ⟨1, one_pos, fun _ _ ↦ eventually_bot⟩
  obtain ⟨φ, hφ⟩ := exists_tendsto_trace_timeTranslate_sub P hC
  have hev := hφ (ε / 3) (by positivity)
  obtain ⟨i₀, hi₀⟩ := hev.exists
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.mp
    (continuous_trace_timeTranslate_sub (P.heat_nonneg i₀) (P.heat_le_one i₀)
      (P.heat_injective i₀) (C i₀)).continuousAt (ε / 3) (by positivity)
  refine ⟨min 1 δ₁, lt_min one_pos hδ₁, fun δ hδ ↦ ?_⟩
  obtain ⟨hδ1, hδ2⟩ := lt_min_iff.mp hδ.2
  filter_upwards [hev] with i hi
  refine thermalDefect_le_of_norm_trace_le hδ.1 fun t ht ↦ ?_
  have h1 := hi ⟨t, by linarith [ht.1], by linarith [ht.2]⟩
  have h2 := hi₀ ⟨t, by linarith [ht.1], by linarith [ht.2]⟩
  have h3 := hcont (x := t) (by
    rw [Real.dist_eq, sub_zero]; exact (abs_le.mpr ⟨ht.1.le, ht.2⟩).trans_lt hδ2)
  rw [timeTranslate_zero (P.heat_nonneg i₀) (P.heat_le_one i₀) (P.heat_injective i₀), sub_self,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.toLinearMap_zero, map_zero, dist_zero_right] at h3
  calc _ ≤ _ := norm_le_norm_sub_add _ (φ _)
    _ ≤ _ := add_le_add_right (norm_le_norm_sub_add (φ _) _) _
    _ ≤ ε := by rw [norm_sub_rev (φ _)]; linarith

/-- Full output convergence implies thermal continuity. -/
private theorem thermallyContinuous_of_fullOutput (P : HeatLimit l K G 𝓗)
    {B : ∀ i, K i →L[ℂ] K i} {b : 𝓗 →L[ℂ] 𝓗}
    (hB : P.FullOutput (Θ := Unit) (fun _ ↦ B) (fun _ ↦ b)) : P.ThermallyContinuous B := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_eventually_thermalDefect_le P hB (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_eventually_thermalDefect_le P hB.adjoint (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ ↦ ?_⟩
  obtain ⟨hlt1, hlt2⟩ := lt_min_iff.mp hδ.2
  filter_upwards [h1 δ ⟨hδ.1, hlt1⟩, h2 δ ⟨hδ.1, hlt2⟩] with i hi1 hi2
  linarith

/-- For a bounded family of probes `B` with weak limit `b` on a heat limit, along any filter, the
following are equivalent: `B` is thermally continuous; `B` does not escape to high energy; `B`
converges to `b` in full output; the squares `B† B` and `B B†` have the weak limits `b† b` and
`b b†`. `module: thermal-probe-criterion.criterion` -/
theorem HeatLimit.thermal_probe_criterion (P : HeatLimit l K G 𝓗) (B : ∀ i, K i →L[ℂ] K i)
    (hB : ∃ M : ℝ, ∀ i, ‖B i‖ ≤ M) (b : 𝓗 →L[ℂ] 𝓗) (hw : P.HasWeakLimit B b) :
    [P.ThermallyContinuous B,
      P.NoEscape B,
      P.FullOutput (Θ := Unit) (fun _ ↦ B) (fun _ ↦ b),
      P.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (B i) ∘L B i)
          (ContinuousLinearMap.adjoint b ∘L b) ∧
        P.HasWeakLimit (fun i ↦ B i ∘L ContinuousLinearMap.adjoint (B i))
          (b ∘L ContinuousLinearMap.adjoint b)].TFAE := by
  tfae_have 1 ↔ 2 := P.thermallyContinuous_iff_noEscape B hB
  tfae_have 2 → 3 := P.fullOutput_of_noEscape B hB b hw
  tfae_have 3 → 1 := thermallyContinuous_of_fullOutput P
  tfae_have 3 ↔ 4 := (P.fullOutput_iff_squares B hB b).trans (and_iff_right hw)
  tfae_finish

end CftAnyons
