/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StripGenerator
public import CftAnyons.ForMathlib.ContinuousLinearMapBounds
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The resolvent and heat functions of a positive contraction -/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : H →L[ℂ] H}

namespace StripGeneratorCalculus

/-- The real spectrum of a positive contraction lies in the scalar strip interval.
`module: strip-generator-calculus.basic` -/
theorem spectrum_subset (h0 : 0 ≤ X) (h1 : X ≤ 1) :
    spectrum ℝ X ⊆ Icc (0 : ℝ) 1 := by
  intro u hu
  have hX : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  exact ⟨(algebraMap_le_iff_le_spectrum (ha := hX)).mp (by simpa using h0) u hu,
    (le_algebraMap_iff_spectrum_le (ha := hX)).mp (by simpa using h1) u hu⟩

private theorem log_le_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Real.log u ≤ 0 := Real.log_nonpos hu.1 hu.2

private theorem tendsto_one_sub_log :
    Tendsto (fun u : ℝ ↦ 1 - Real.log u) (𝓝[>] 0) atTop := by
  simpa only [sub_eq_add_neg, Function.comp_apply] using
    (tendsto_atTop_add_const_left _ 1 (tendsto_neg_atBot_atTop.comp
      Real.tendsto_log_nhdsGT_zero))

private theorem cwa_Icc_zero {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    ContinuousWithinAt f (Icc 0 1) 0 := by
  rw [← continuousWithinAt_sdiff_self]
  exact hf.mono_left (nhdsWithin_mono _ fun u hu ↦
    lt_of_le_of_ne hu.1.1 (Ne.symm (show u ≠ 0 from hu.2)))

/-- Continuity of the scalar log-resolvent on the strip interval.
`module: strip-generator-calculus.basic` -/
theorem continuousOn_resolvent :
    ContinuousOn (fun u : ℝ ↦ if u = 0 then 0 else (1 - Real.log u)⁻¹) (Icc 0 1) := by
  intro u hu
  by_cases hu0 : u = 0
  · subst u
    apply cwa_Icc_zero
    simp only [ite_true]
    refine (tendsto_inv_atTop_zero.comp tendsto_one_sub_log).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu
    simp [ne_of_gt (show 0 < u from hu)]
  · have hlog := Real.continuousAt_log hu0
    have hc : ContinuousAt (fun v : ℝ ↦ (1 - Real.log v)⁻¹) u :=
      (continuousAt_const.sub hlog).inv₀ (by change 1 - Real.log u ≠ 0; linarith [log_le_zero hu])
    apply (hc.congr ?_).continuousWithinAt
    filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton (show u ∈ {0}ᶜ from hu0)] with v hv
    simp [show v ≠ 0 from hv]

/-- Continuity of the scalar symbol of a generator power followed by heat regularization.
`module: strip-generator-calculus.powers` -/
theorem continuousOn_power_heat (s : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (fun u : ℝ ↦ if u = 0 then 0 else (1 - Real.log u) ^ s * u ^ τ)
      (Icc 0 1) := by
  intro u hu
  by_cases hu0 : u = 0
  · subst u
    apply cwa_Icc_zero
    simp only [ite_true]
    have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s : ℝ) τ hτ).comp
      tendsto_one_sub_log).const_mul (Real.exp τ)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with v hv
    have hvp : 0 < v := hv
    simp only [Function.comp_apply, Real.rpow_natCast, ite_eq_right hvp.ne',
      Real.rpow_def_of_pos hvp]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  · have hlog := Real.continuousAt_log hu0
    have hc : ContinuousAt (fun v : ℝ ↦ (1 - Real.log v) ^ s * v ^ τ) u :=
      ((continuousAt_const.sub hlog).pow s).mul
        (continuousAt_id.rpow_const (Or.inl hu0))
    apply (hc.congr ?_).continuousWithinAt
    filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton (show u ∈ {0}ᶜ from hu0)] with v hv
    simp [show v ≠ 0 from hv]

/-- A positive real power of a positive contraction is a log-resolvent power times the
regularized generator symbol. `module: strip-generator-calculus.powers` -/
theorem rpow_eq_resolvent_pow_mul (h0 : 0 ≤ X) (h1 : X ≤ 1) (s : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    X ^ τ = logResolvent X ^ s *
      cfc (fun u : ℝ ↦ if u = 0 then 0 else (1 - Real.log u) ^ s * u ^ τ) X := by
  have hX : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  have hspec := spectrum_subset h0 h1
  have hR := continuousOn_resolvent.mono hspec
  rw [CFC.rpow_eq_cfc_real h0, logResolvent, ← cfc_pow _ _ _ hR]
  rw [← cfc_mul (fun u : ℝ ↦ (if u = 0 then 0 else (1 - Real.log u)⁻¹) ^ s) _ X
    (hR.pow s) ((continuousOn_power_heat s hτ).mono hspec)]
  apply cfc_congr
  intro u hu
  by_cases hz : u = 0
  · simp [hz, Real.zero_rpow hτ.ne']
  · have hn : 1 - Real.log u ≠ 0 := by linarith [log_le_zero (hspec hu)]
    simp [hz, hn]

/-- The log-resolvent is an injective positive contraction.
`module: strip-generator-calculus.basic` -/
theorem resolvent_properties (h0 : 0 ≤ X) (h1 : X ≤ 1) (hi : Function.Injective X) :
    Function.Injective (logResolvent X) ∧ 0 ≤ logResolvent X ∧ logResolvent X ≤ 1 := by
  have hX : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  have hspec := spectrum_subset h0 h1
  have hf := continuousOn_resolvent.mono hspec
  have hprod := rpow_eq_resolvent_pow_mul h0 h1 1 one_pos
  rw [CFC.rpow_one X h0, pow_one] at hprod
  refine ⟨?_, ?_, ?_⟩
  · have hcomm := cfc_commute_cfc (a := X)
        (fun u : ℝ ↦ if u = 0 then 0 else (1 - Real.log u) ^ 1 * u ^ (1 : ℝ))
        (fun u : ℝ ↦ if u = 0 then 0 else (1 - Real.log u)⁻¹)
    rw [← logResolvent] at hcomm
    rw [← hcomm.eq] at hprod
    rw [hprod] at hi
    intro x y he
    apply hi
    exact congrArg (fun w : H ↦ (cfc (fun u : ℝ ↦
      if u = 0 then 0 else (1 - Real.log u) ^ 1 * u ^ (1 : ℝ)) X : H →L[ℂ] H) w) he
  · unfold logResolvent
    apply cfc_nonneg
    intro u hu
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (by linarith [log_le_zero (hspec hu)])
  · rw [logResolvent, ← cfc_const_one ℝ X]
    apply (cfc_le_iff _ _ _ hf continuousOn_const).2
    intro u hu
    split_ifs
    · exact zero_le_one
    · exact inv_le_one_of_one_le₀ (by linarith [log_le_zero (hspec hu)])

/-- Graph membership for the strip generator is the resolvent equation.
`module: strip-generator-calculus.basic` -/
theorem mem_stripGraph_iff (hi : Function.Injective (logResolvent X)) {x y : H} :
    (x, y) ∈ (stripGenerator X).graph ↔ logResolvent X (x + y) = x := by
  rw [stripGenerator_graph hi]
  constructor
  · rintro ⟨v, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    change logResolvent X (logResolvent X v + (v - logResolvent X v)) = _
    rw [add_sub_cancel]
    rfl
  · intro h
    exact ⟨x + y, Prod.ext h (by change x + y - logResolvent X (x + y) = y; rw [h]; abel)⟩

/-- The strip generator of an injective positive contraction is self-adjoint.
`module: strip-generator-calculus.basic` -/
theorem generator_selfAdjoint (h0 : 0 ≤ X) (h1 : X ≤ 1) (hi : Function.Injective X) :
    IsSelfAdjoint (stripGenerator X) := by
  obtain ⟨hR, hR0, _⟩ := resolvent_properties h0 h1 hi
  have hRa : IsSelfAdjoint (logResolvent X) := IsSelfAdjoint.of_nonneg hR0
  have hd : Dense ((stripGenerator X).domain : Set H) := by
    rw [stripGenerator_domain]
    exact hRa.denseRange_of_injective hR
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd]
  ext ⟨x, y⟩
  rw [Submodule.mem_adjoint_iff, mem_stripGraph_iff hR]
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hRa)
  have he (v : H) :
      ⟪v - logResolvent X v, x⟫_ℂ - ⟪logResolvent X v, y⟫_ℂ =
      ⟪v, x - logResolvent X (x + y)⟫_ℂ := by
    have hs (w : H) : ⟪logResolvent X v, w⟫_ℂ = ⟪v, logResolvent X w⟫_ℂ := hsym v w
    rw [inner_sub_left, inner_sub_right, map_add, inner_add_right, hs, hs]
    abel
  constructor
  · intro h
    have hzero (v : H) : ⟪v, x - logResolvent X (x + y)⟫_ℂ = 0 := by
      rw [← he]
      apply h
      rw [mem_stripGraph_iff hR, add_sub_cancel]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp (hzero _))).symm
  · intro hx a b hab
    have hv := mem_stripGraph_iff hR |>.mp hab
    simpa only [hv, hx, add_sub_cancel_left, sub_self, inner_zero_right] using he (a + b)

end StripGeneratorCalculus
end CftAnyons
