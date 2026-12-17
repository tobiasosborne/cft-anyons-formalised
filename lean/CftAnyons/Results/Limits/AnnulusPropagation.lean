/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SpectralSubspace
public import CftAnyons.ForMathlib.FunctionalCalculusIntertwining
public import CftAnyons.ForMathlib.OperatorExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Propagation of the annular residual -/

@[expose] public section

open scoped Topology InnerProductSpace InnerProduct
open Filter Set ContinuousLinearMap NormedSpace

namespace CftAnyons.Annulus

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The power defect is at most the number of steps times the one-step residual.
`module: annulus-propagation.power` -/
theorem norm_pow_comp_sub_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (h0 : 0 ≤ A) (h1 : A ≤ 1) (Λ : K →L[ℂ] K)
    (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (X : K →L[ℂ] H) (k : ℕ) :
    ‖(A ^ k) ∘L X - X ∘L (Λ ^ k)‖ ≤ k * ‖A ∘L X - X ∘L Λ‖ :=
  ContinuousLinearMap.norm_pow_comp_sub_le_of_positive_contractions A h0 h1 Λ hΛ0 hΛ1 X k

section Functional

variable {ι : Type*} {l : Filter ι} {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

/-- A fixed continuous function of the positive contractions has vanishing intertwining defect.
`module: annulus-propagation.functional` -/
theorem tendsto_cfc_comp_sub_apply
    (A : ∀ i, H i →L[ℂ] H i) (h0 : ∀ i, 0 ≤ A i) (h1 : ∀ i, A i ≤ 1)
    (Λ : K →L[ℂ] K) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (X : ∀ i, K →L[ℂ] H i)
    (B : ℝ) (hX : ∀ᶠ i in l, ‖X i‖ ≤ B)
    (hR : Tendsto (fun i ↦ ‖A i ∘L X i - X i ∘L Λ‖) l (𝓝 0))
    (g : C(Icc (0 : ℝ) 1, ℂ)) :
    let ext : ℂ → ℂ := fun z ↦ IccExtend zero_le_one g z.re
    Tendsto (fun i ↦ ‖cfc ext (A i) ∘L X i - X i ∘L cfc ext Λ‖) l (𝓝 0) :=
  ContinuousLinearMap.tendsto_cfc_comp_sub_apply A h0 h1 Λ hΛ0 hΛ1 X B hX hR g

/-- The continuous functional calculus defect tends to zero uniformly on a compact family.
`module: annulus-propagation.functional` -/
theorem eventually_norm_cfc_comp_sub_lt
    (A : ∀ i, H i →L[ℂ] H i) (h0 : ∀ i, 0 ≤ A i) (h1 : ∀ i, A i ≤ 1)
    (Λ : K →L[ℂ] K) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (X : ∀ i, K →L[ℂ] H i)
    (B : ℝ) (hX : ∀ᶠ i in l, ‖X i‖ ≤ B)
    (hR : Tendsto (fun i ↦ ‖A i ∘L X i - X i ∘L Λ‖) l (𝓝 0))
    (𝒦 : Set C(Icc (0 : ℝ) 1, ℂ)) (h𝒦 : IsCompact 𝒦) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ g ∈ 𝒦,
      let ext : ℂ → ℂ := fun z ↦ IccExtend zero_le_one g z.re
      ‖cfc ext (A i) ∘L X i - X i ∘L cfc ext Λ‖ < ε :=
  ContinuousLinearMap.eventually_norm_cfc_comp_sub_lt A h0 h1 Λ hΛ0 hΛ1 X B hX hR 𝒦 h𝒦

/-- The supremum of the functional calculus defects over a compact family tends to zero.
`module: annulus-propagation.functional` -/
theorem tendsto_cfc_comp_sub
    (A : ∀ i, H i →L[ℂ] H i) (h0 : ∀ i, 0 ≤ A i) (h1 : ∀ i, A i ≤ 1)
    (Λ : K →L[ℂ] K) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (X : ∀ i, K →L[ℂ] H i)
    (B : ℝ) (hX : ∀ᶠ i in l, ‖X i‖ ≤ B)
    (hR : Tendsto (fun i ↦ ‖A i ∘L X i - X i ∘L Λ‖) l (𝓝 0))
    (𝒦 : Set C(Icc (0 : ℝ) 1, ℂ)) (h𝒦 : IsCompact 𝒦) :
    Tendsto (fun i ↦ ⨆ g : 𝒦,
      let ext : ℂ → ℂ := fun z ↦ IccExtend zero_le_one g z.re
      ‖cfc ext (A i) ∘L X i - X i ∘L cfc ext Λ‖) l (𝓝 0) :=
  ContinuousLinearMap.tendsto_cfc_comp_sub A h0 h1 Λ hΛ0 hΛ1 X B hX hR 𝒦 h𝒦

end Functional

private noncomputable def intervalFunction (g : C(Icc (0 : ℝ) 1, ℂ)) (z : ℂ) : ℂ :=
  IccExtend zero_le_one g z.re

private theorem exp_neg_smul_mem_Icc {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (T : A) (hT : 0 ≤ T) {t : ℝ} (ht : 0 ≤ t) :
    exp (-t • T) ∈ Icc (0 : A) 1 := by
  rw [← CFC.cfc_exp_neg_smul T (.of_nonneg hT)]
  exact ⟨cfc_nonneg fun _ _ ↦ Real.exp_nonneg _,
    cfc_le_one _ T fun x hx ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (spectrum_nonneg_of_nonneg hT hx))⟩

private theorem norm_exp_neg_smul_le_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (T : A) (hT : 0 ≤ T) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (-t • T)‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _ (exp_neg_smul_mem_Icc T hT ht).1).2
    (exp_neg_smul_mem_Icc T hT ht).2

private noncomputable def complexify (g : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun x ↦ g x, Complex.continuous_ofReal.comp g.continuous⟩

private theorem cfc_intervalFunction_exp {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (T : A) (hT : 0 ≤ T) {t : ℝ} (ht : 0 ≤ t)
    (g : C(Icc (0 : ℝ) 1, ℝ)) (f : ℝ → ℝ)
    (hg : ∀ d : ℝ, ∀ hd : 0 ≤ d,
      g ⟨Real.exp (-t * d), Real.exp_nonneg _, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hd)⟩ = f d) :
    cfc (intervalFunction (complexify g)) (exp (-t • T)) = cfc f T := by
  have hsa := IsSelfAdjoint.of_nonneg hT
  change cfc (fun z : ℂ ↦ ((IccExtend zero_le_one g z.re : ℝ) : ℂ)) (exp (-t • T)) = _
  rw [← cfc_real_eq_complex _ ((IsSelfAdjoint.all _).smul hsa).exp,
    ← CFC.cfc_exp_neg_smul T hsa, ← cfc_comp' _ _ _ (by
      exact ((continuous_IccExtend_iff (h := zero_le_one)).2 g.continuous).continuousOn)
      (by fun_prop) hsa]
  apply cfc_congr
  intro d hd
  have hd0 := spectrum_nonneg_of_nonneg hT hd
  change IccExtend zero_le_one g (Real.exp (-t * d)) = f d
  rw [IccExtend_of_mem _ _ ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hd0)⟩]
  exact hg d hd0

private noncomputable def heatPowerFunction (t τ : ℝ) (k : ℕ) (hτ : 0 < τ) (ht : 0 < t) :
    C(Icc (0 : ℝ) 1, ℝ) := by
  let d (x : ℝ) := -Real.log x / t
  let f (x : ℝ) := if x = 0 then 0 else d x ^ k * Real.exp (-τ * d x)
  have hf : ContinuousOn f (Icc 0 1) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x
      refine (show ContinuousWithinAt f (Ici 0) 0 from ?_).mono Icc_subset_Ici_self
      rw [← continuousWithinAt_Ioi_iff_Ici]
      have hlog : Tendsto d (𝓝[>] (0 : ℝ)) atTop := by
        exact (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero).atTop_div_const ht
      have hg := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) τ hτ).comp hlog
      change Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0))
      rw [show f 0 = 0 by simp [f]]
      apply hg.congr'
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with y hy
      simp [f, (mem_Ioi.mp hy).ne', Real.rpow_natCast]
    · have hc : ContinuousAt (fun y ↦ d y ^ k * Real.exp (-τ * d y)) x := by
        have h := Real.continuousAt_log hx0
        unfold d
        fun_prop
      apply hc.continuousWithinAt.congr_of_eventuallyEq _ (by simp [f, hx0])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0)] with y hy
      simp [f, hy]
  exact ⟨fun x ↦ f x, continuousOn_iff_continuous_domRestrict.mp hf⟩

private theorem cfc_heatPowerFunction {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (T : A) (hT : 0 ≤ T) {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) (k : ℕ) :
    cfc (intervalFunction (complexify (heatPowerFunction t τ k hτ ht))) (exp (-t • T)) =
      T ^ k * exp (-τ • T) := by
  have hsa := IsSelfAdjoint.of_nonneg hT
  have he := CFC.cfc_exp_neg_smul T hsa τ
  rw [← he, ← cfc_pow_id (R := ℝ) T k hsa, ← cfc_mul _ _ T (by fun_prop) (by fun_prop)]
  apply cfc_intervalFunction_exp T hT ht.le
  intro d hd
  simp only [heatPowerFunction, ContinuousMap.coe_mk, Real.exp_ne_zero, ite_false, Real.log_exp]
  rw [show -(-t * d) / t = d by field_simp]

private noncomputable def heatTimeFunction (t τ : ℝ) (ht : 0 < t) (hτ : 0 < τ) :
    C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ (x : ℝ) ^ (τ / t),
    (Real.continuous_rpow_const (by positivity)).comp continuous_subtype_val⟩

private theorem cfc_heatTimeFunction {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (T : A) (hT : 0 ≤ T) {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    cfc (intervalFunction (complexify (heatTimeFunction t τ ht hτ))) (exp (-t • T)) =
      exp (-τ • T) := by
  rw [← CFC.cfc_exp_neg_smul T (.of_nonneg hT) τ]
  apply cfc_intervalFunction_exp T hT ht.le
  intro d hd
  simp only [heatTimeFunction, ContinuousMap.coe_mk, ← Real.exp_mul]
  congr 1
  field_simp

section Heat

variable {ι : Type*} {l : Filter ι} {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

/-- The heat intertwining defect tends to zero uniformly on each positive compact time interval.
`module: annulus-propagation.heat` -/
theorem eventually_norm_heat_comp_sub_lt
    (t : ℝ) (ht : 0 < t) (D : ∀ i, H i →L[ℂ] H i) (hD : ∀ i, 0 ≤ D i)
    (Δ : K →L[ℂ] K) (hΔ : 0 ≤ Δ) (X : ∀ i, K →L[ℂ] H i)
    (B : ℝ) (hX : ∀ᶠ i in l, ‖X i‖ ≤ B)
    (hR : Tendsto (fun i ↦ ‖exp (-t • D i) ∘L X i - X i ∘L exp (-t • Δ)‖) l (𝓝 0))
    (a : ℝ) (ha : 0 < a) (b : ℝ) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ τ ∈ Icc a b,
      ‖exp (-τ • D i) ∘L X i - X i ∘L exp (-τ • Δ)‖ < ε := by
  intro ε hε
  let g (τ : Icc a b) := complexify (heatTimeFunction t τ ht (ha.trans_le τ.2.1))
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Complex.continuous_ofReal.comp
    apply continuous_iff_continuousAt.mpr
    intro x
    have hc : ContinuousAt (fun y : Icc a b × Icc (0 : ℝ) 1 ↦
        ((y.2 : ℝ), (y.1 : ℝ) / t)) x := by fun_prop
    exact (Real.continuousAt_rpow_of_pos _ (div_pos (ha.trans_le x.1.2.1) ht)).comp' hc
  have hc : IsCompact (range g) := isCompact_range hg
  have hv := eventually_norm_cfc_comp_sub_lt (fun i ↦ exp (-t • D i))
    (fun i ↦ (exp_neg_smul_mem_Icc (D i) (hD i) ht.le).1)
    (fun i ↦ (exp_neg_smul_mem_Icc (D i) (hD i) ht.le).2)
    (exp (-t • Δ)) (exp_neg_smul_mem_Icc Δ hΔ ht.le).1 (exp_neg_smul_mem_Icc Δ hΔ ht.le).2
    X B hX hR (range g) hc ε hε
  filter_upwards [hv] with i hi τ hτ
  have hh := hi (g ⟨τ, hτ⟩) (mem_range_self _)
  change ‖cfc (intervalFunction (g ⟨τ, hτ⟩)) (exp (-t • D i)) ∘L X i -
    X i ∘L cfc (intervalFunction (g ⟨τ, hτ⟩)) (exp (-t • Δ))‖ < ε at hh
  simpa only [g, cfc_heatTimeFunction _ (hD i) ht, cfc_heatTimeFunction _ hΔ ht] using hh

/-- Heat convergence is uniform on positive compact time intervals, and each heat derivative
intertwines in the limit. `module: annulus-propagation.heat` -/
theorem tendsto_heat_comp_sub
    (t : ℝ) (ht : 0 < t) (D : ∀ i, H i →L[ℂ] H i) (hD : ∀ i, 0 ≤ D i)
    (Δ : K →L[ℂ] K) (hΔ : 0 ≤ Δ) (X : ∀ i, K →L[ℂ] H i)
    (B : ℝ) (hX : ∀ᶠ i in l, ‖X i‖ ≤ B)
    (hR : Tendsto (fun i ↦ ‖exp (-t • D i) ∘L X i - X i ∘L exp (-t • Δ)‖) l (𝓝 0)) :
    (∀ a : ℝ, 0 < a → ∀ b : ℝ, Tendsto (fun i ↦ ⨆ τ : Icc a b,
      ‖exp (-(τ : ℝ) • D i) ∘L X i - X i ∘L exp (-(τ : ℝ) • Δ)‖) l (𝓝 0)) ∧
    (∀ k : ℕ, ∀ τ : ℝ, 0 < τ → Tendsto (fun i ↦
      ‖((D i) ^ k * exp (-τ • D i)) ∘L X i - X i ∘L (Δ ^ k * exp (-τ • Δ))‖) l (𝓝 0)) := by
  constructor
  · intro a ha b
    apply Filter.tendsto_iSup_of_eventually_uniform_nonneg _ (fun _ _ ↦ norm_nonneg _)
    · intro i
      refine ⟨2 * ‖X i‖, ?_⟩
      rintro _ ⟨τ, rfl⟩
      have hτ : 0 ≤ (τ : ℝ) := ha.le.trans τ.2.1
      refine (norm_sub_le _ _).trans ?_
      calc
        _ ≤ ‖exp (-(τ : ℝ) • D i)‖ * ‖X i‖ + ‖X i‖ * ‖exp (-(τ : ℝ) • Δ)‖ :=
          add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
        _ ≤ 1 * ‖X i‖ + ‖X i‖ * 1 := by
          exact add_le_add
            (mul_le_mul_of_nonneg_right (norm_exp_neg_smul_le_one _ (hD i) hτ) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_exp_neg_smul_le_one _ hΔ hτ) (norm_nonneg _))
        _ = _ := by ring
    · intro ε hε
      filter_upwards [eventually_norm_heat_comp_sub_lt t ht D hD Δ hΔ X B hX hR a ha b ε hε]
        with i hi τ
      exact hi τ τ.2
  · intro k τ hτ
    let g := complexify (heatPowerFunction t τ k hτ ht)
    have h := tendsto_cfc_comp_sub_apply (fun i ↦ exp (-t • D i))
      (fun i ↦ (exp_neg_smul_mem_Icc (D i) (hD i) ht.le).1)
      (fun i ↦ (exp_neg_smul_mem_Icc (D i) (hD i) ht.le).2)
      (exp (-t • Δ)) (exp_neg_smul_mem_Icc Δ hΔ ht.le).1 (exp_neg_smul_mem_Icc Δ hΔ ht.le).2
      X B hX hR g
    change Tendsto (fun i ↦ ‖cfc (intervalFunction g) (exp (-t • D i)) ∘L X i -
      X i ∘L cfc (intervalFunction g) (exp (-t • Δ))‖) l (𝓝 0) at h
    simpa only [g, cfc_heatPowerFunction _ (hD _) ht hτ, cfc_heatPowerFunction _ hΔ ht hτ] using h

/-- A bounded higher moment gives convergence of each lower undamped moment.
`module: annulus-propagation.moments` -/
theorem tendsto_pow_comp_sub_of_moment
    (t : ℝ) (ht : 0 < t) (D : ∀ i, H i →L[ℂ] H i) (hD : ∀ i, 0 ≤ D i)
    (Δ : K →L[ℂ] K) (hΔ : 0 ≤ Δ) (X : ∀ i, K →L[ℂ] H i)
    (B : ℝ) (hX : ∀ᶠ i in l, ‖X i‖ ≤ B)
    (hR : Tendsto (fun i ↦ ‖exp (-t • D i) ∘L X i - X i ∘L exp (-t • Δ)‖) l (𝓝 0))
    (k m : ℕ) (hkm : k < m)
    (hmom : ∃ C : ℝ, ∀ᶠ i in l, ‖((D i) ^ m) ∘L X i‖ ≤ C) :
    Tendsto (fun i ↦ ‖((D i) ^ k) ∘L X i - X i ∘L (Δ ^ k)‖) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hmom
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := 1 + max 0 B + max 0 C + max 0 B * (1 + ‖Δ ^ m‖)
  have hM : 0 < M := by positivity
  let τ := ε / (2 * M)
  have hτ : 0 < τ := by positivity
  have hheat := (tendsto_heat_comp_sub t ht D hD Δ hΔ X B hX hR).2 k τ hτ
  filter_upwards [hX, hC, hheat.eventually_lt_const (show 0 < ε / 2 by positivity)] with i hi hCi hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  let A := D i ^ k * exp (-τ • D i)
  let L := Δ ^ k * exp (-τ • Δ)
  have hleft := norm_undamped_sub_le (D i) (hD i) (X i) hkm hτ.le
  have hright : ‖Δ ^ k - L‖ ≤ τ * (1 + ‖Δ ^ m‖) := by
    have := norm_undamped_sub_le Δ hΔ (1 : K →L[ℂ] K) hkm hτ.le
    simp only [← mul_def, mul_one] at this
    exact this.trans (by gcongr; exact (IsStarProjection.one (K →L[ℂ] K)).norm_le)
  have he : (D i ^ k) ∘L X i - X i ∘L (Δ ^ k) =
      (A ∘L X i - X i ∘L L) + ((D i ^ k - A) ∘L X i - X i ∘L (Δ ^ k - L)) := by
    simp only [sub_comp, comp_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans_lt
  refine (add_lt_add_of_lt_of_le hh (show _ ≤ ε / 2 from ?_)).trans_le (by linarith)
  refine (norm_sub_le _ _).trans ?_
  have hiB := hi.trans (le_max_right 0 B)
  have hiC := hCi.trans (le_max_right 0 C)
  calc
    _ ≤ τ * (max 0 B + max 0 C) + max 0 B * (τ * (1 + ‖Δ ^ m‖)) := by
      refine add_le_add (hleft.trans ?_) ((opNorm_comp_le _ _).trans ?_)
      · gcongr
      · exact mul_le_mul hiB hright (norm_nonneg _) (le_max_left _ _)
    _ ≤ τ * M := by dsimp [M]; nlinarith
    _ = ε / 2 := by dsimp [τ]; field_simp

end Heat

private theorem exp_neg_smul_apply_eigenvector {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (t d : ℝ) (v : H) (hv : T v = (d : ℂ) • v) :
    exp (-t • T) v = (Real.exp (-t * d) : ℂ) • v := by
  have he : (-t • T) v = ((-t * d : ℝ) : ℂ) • v := by
    rw [smul_apply, hv, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    push_cast
    rfl
  rw [exp_apply_of_apply_eq_smul _ _ _ he, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]

private theorem norm_le_div_of_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H) (v w : H)
    {d : ℝ} (hd : 0 < d) (h : ∀ j, d * ‖⟪b j, v⟫_ℂ‖ ≤ ‖⟪b j, w⟫_ℂ‖) :
    ‖v‖ ≤ ‖w‖ / d := by
  apply (le_div_iff₀ hd).2
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_pow, mul_comm ‖⟪b j, v⟫_ℂ‖]
  exact pow_le_pow_left₀ (by positivity) (h j) _

/-- The residual controls the weight outside either spectral window separated from the
target energy. `module: annulus-propagation.windows` -/
theorem norm_window_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (t : ℝ) (ht : 0 < t) (D : H →L[ℂ] H) (hD : 0 ≤ D)
    (X : K →L[ℂ] H) (Δ : K →L[ℂ] K) (_hΔ : 0 ≤ Δ)
    (e : K) (δ : ℝ) (he : Δ e = (δ : ℂ) • e) :
    let R := exp (-t • D) ∘L X - X ∘L exp (-t • Δ)
    (∀ E : ℝ, δ < E → ‖(1 - (spectralSubspaceLE D E).starProjection) (X e)‖ ≤
      ‖R e‖ / (Real.exp (-t * δ) - Real.exp (-t * E))) ∧
    (∀ E : ℝ, E < δ → ‖(spectralSubspaceLE D E).starProjection (X e)‖ ≤
      ‖R e‖ / (Real.exp (-t * E) - Real.exp (-t * δ))) := by
  intro R
  let y := X e
  have hsa : IsSelfAdjoint D := .of_nonneg hD
  have hsym := isSelfAdjoint_iff_isSymmetric.mp hsa
  let b := hsym.eigenvectorBasis rfl
  let d := hsym.eigenvalues rfl
  let u (x : ℝ) := Real.exp (-t * x)
  have hu : StrictAnti u := fun x z hx ↦ Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left hx (neg_neg_of_pos ht))
  have hDexp : IsSelfAdjoint (exp (-t • D)) := ((IsSelfAdjoint.all _).smul hsa).exp
  have heig (j) : D (b j) = (d j : ℂ) • b j :=
    hsym.apply_eigenvectorBasis rfl j
  have hcoord (j) : ⟪b j, R e⟫_ℂ = ↑(u (d j) - u δ) * ⟪b j, y⟫_ℂ := by
    change ⟪b j, exp (-t • D) y - X (exp (-t • Δ) e)⟫_ℂ = _
    rw [inner_sub_right, ← adjoint_inner_left, hDexp.adjoint_eq,
      exp_neg_smul_apply_eigenvector _ _ _ _ (heig j),
      exp_neg_smul_apply_eigenvector _ _ _ _ he, map_smul, inner_smul_left, inner_smul_right]
    change star ((u (d j) : ℝ) : ℂ) * _ - (u δ : ℂ) * _ = _
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sub, sub_mul]
  have hcut (E : ℝ) (j) :
      (d j ≤ E → ⟪b j, (1 - (spectralSubspaceLE D E).starProjection) y⟫_ℂ = 0) ∧
      (E < d j → ⟪b j, (spectralSubspaceLE D E).starProjection y⟫_ℂ = 0) := by
    let P := spectralSubspaceLE D E
    have hu₂ : y - P.starProjection y ∈ Pᗮ := P.sub_starProjection_mem_orthogonal y
    have hl := P.starProjection_apply_mem y
    have hc₁ := (mem_orthogonal_spectralSubspaceLE_iff hsym rfl).mp hu₂ j
    have hc₂ := (mem_spectralSubspaceLE_iff hsym rfl).mp hl j
    constructor
    · intro hj
      have hc : b.repr (y - P.starProjection y) j = 0 := hc₁ hj
      rw [b.repr_apply_apply] at hc
      simpa only [sub_apply, one_apply_eq_self] using hc
    · intro hj
      have hc : b.repr (P.starProjection y) j = 0 := hc₂ hj
      rw [b.repr_apply_apply] at hc
      exact hc
  have hsplit (E : ℝ) (j) :
      ⟪b j, (1 - (spectralSubspaceLE D E).starProjection) y⟫_ℂ +
        ⟪b j, (spectralSubspaceLE D E).starProjection y⟫_ℂ = ⟪b j, y⟫_ℂ := by
    simp [inner_sub_right]
  have hncoord (j) : ‖⟪b j, R e⟫_ℂ‖ = |u (d j) - u δ| * ‖⟪b j, y⟫_ℂ‖ := by
    rw [hcoord, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · intro E hE
    refine norm_le_div_of_inner_le b ((1 - (spectralSubspaceLE D E).starProjection) y)
      (R e) (sub_pos.mpr (hu hE)) fun j ↦ ?_
    rcases le_or_gt (d j) E with hj | hj
    · rw [(hcut E j).1 hj, norm_zero, mul_zero]
      exact norm_nonneg _
    · have h' := hsplit E j
      rw [(hcut E j).2 hj, add_zero] at h'
      rw [h', hncoord]
      exact mul_le_mul_of_nonneg_right
        ((sub_le_sub_left (hu hj).le _).trans (by
          rw [← neg_sub]
          exact neg_le_abs _)) (norm_nonneg _)
  · intro E hE
    refine norm_le_div_of_inner_le b ((spectralSubspaceLE D E).starProjection y)
      (R e) (sub_pos.mpr (hu hE)) fun j ↦ ?_
    rcases le_or_gt (d j) E with hj | hj
    · have h' := hsplit E j
      rw [(hcut E j).1 hj, zero_add] at h'
      rw [h', hncoord]
      exact mul_le_mul_of_nonneg_right
        ((sub_le_sub_right (hu.antitone hj) _).trans (le_abs_self _)) (norm_nonneg _)
    · rw [(hcut E j).2 hj, norm_zero, mul_zero]
      exact norm_nonneg _

end CftAnyons.Annulus
