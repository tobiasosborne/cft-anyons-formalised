/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Multiplication by the indicator of a set on `Lp`

The measure is arbitrary. The operator multiplies a function by the indicator of a measurable set.
On `L²` an operator that commutes with the multiplications by the indicators of countably many sets
commutes with the multiplication by the indicator of their union. If `s` and `t` are disjoint sets
of finite nonzero measure, some operator on `L²` does not commute with the indicator of `s` and
commutes with the indicator of every set disjoint from both.
-/

@[expose] public section

open Set
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}

section general

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- Multiplication by the indicator of a measurable set, as a bounded operator on `Lp`. -/
noncomputable def indicatorCLM (hs : MeasurableSet s) : Lp E p μ →L[𝕜] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [← indicator_add']
        exact congrArg (fun y ↦ s.indicator (fun _ ↦ y) x) hx
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c f] with x hx
        by_cases h : x ∈ s
        · rw [indicator_of_mem h, hx, Pi.smul_apply, Pi.smul_apply, indicator_of_mem h]
        · rw [indicator_of_notMem h, Pi.smul_apply, indicator_of_notMem h, smul_zero] }
    1 fun f ↦ by
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [MemLp.coeFn_toLp ((Lp.memLp f).indicator hs.nullMeasurableSet)] with x hx
      change ‖((Lp.memLp f).indicator hs.nullMeasurableSet).toLp _ x‖ ≤ ‖f x‖
      rw [hx]
      exact norm_indicator_le_norm_self _ _

/-- The operator restricts a representative to the set almost everywhere. -/
theorem coeFn_indicatorCLM (hs : MeasurableSet s) (f : Lp E p μ) :
    indicatorCLM 𝕜 hs f =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator hs.nullMeasurableSet)

/-- The operator depends on the set only up to a null set. -/
theorem indicatorCLM_congr (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s =ᵐ[μ] t) :
    (indicatorCLM 𝕜 hs : Lp E p μ →L[𝕜] Lp E p μ) = indicatorCLM 𝕜 ht := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_indicatorCLM 𝕜 hs f, coeFn_indicatorCLM 𝕜 ht f, h.mem_iff] with x h₁ h₂ h₃
  rw [h₁, h₂]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem (h₃.mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (h₃.not.mp hx)]

/-- The product of two such operators belongs to the intersection of the sets. -/
theorem indicatorCLM_mul_indicatorCLM (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (indicatorCLM 𝕜 hs * indicatorCLM 𝕜 ht : Lp E p μ →L[𝕜] Lp E p μ) =
      indicatorCLM 𝕜 (hs.inter ht) := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_indicatorCLM 𝕜 hs (indicatorCLM 𝕜 ht f), coeFn_indicatorCLM 𝕜 ht f,
    coeFn_indicatorCLM 𝕜 (hs.inter ht) f] with x h₁ h₂ h₃
  rw [mul_apply_eq_comp, h₁, h₃, ← indicator_indicator]
  by_cases hx : x ∈ s <;> simp [hx, h₂]

/-- Any two such operators commute. -/
theorem commute_indicatorCLM (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Commute (indicatorCLM 𝕜 hs : Lp E p μ →L[𝕜] Lp E p μ) (indicatorCLM 𝕜 ht) := by
  rw [Commute, SemiconjBy, indicatorCLM_mul_indicatorCLM, indicatorCLM_mul_indicatorCLM]
  exact indicatorCLM_congr 𝕜 _ _ (by rw [inter_comm])

/-- The operator annihilates exactly the functions that vanish almost everywhere on the set. -/
theorem indicatorCLM_apply_eq_zero_iff (hs : MeasurableSet s) (f : Lp E p μ) :
    indicatorCLM 𝕜 hs f = 0 ↔ ∀ᵐ x ∂μ, x ∈ s → f x = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro h
    filter_upwards [h, coeFn_indicatorCLM 𝕜 hs f] with x h₁ h₂ hx
    rwa [h₂, indicator_of_mem hx] at h₁
  · intro h
    filter_upwards [h, coeFn_indicatorCLM 𝕜 hs f] with x h₁ h₂
    rw [h₂]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, h₁ hx, Pi.zero_apply]
    · rw [indicator_of_notMem hx, Pi.zero_apply]

/-- The operator annihilates the constants supported on a disjoint set. -/
theorem indicatorCLM_indicatorConstLp_of_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) (h : Disjoint s t) (c : E) :
    indicatorCLM 𝕜 hs (indicatorConstLp p ht hμt c) = 0 := by
  rw [indicatorCLM_apply_eq_zero_iff]
  filter_upwards [indicatorConstLp_coeFn (p := p) (hs := ht) (hμs := hμt) (c := c)] with x hx hxs
  rw [hx, indicator_of_notMem (disjoint_left.mp h hxs)]

/-- The operator fixes the constants supported on the set itself. -/
theorem indicatorCLM_indicatorConstLp_self (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E) :
    indicatorCLM 𝕜 hs (indicatorConstLp p hs hμs c) = indicatorConstLp p hs hμs c := by
  apply Lp.ext
  filter_upwards [coeFn_indicatorCLM 𝕜 hs (indicatorConstLp p hs hμs c),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c)] with x h₁ h₂
  rw [h₁]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, h₂, indicator_of_notMem hx]

end general

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- On `L²` the multiplication by an indicator is self-adjoint. -/
theorem isSelfAdjoint_indicatorCLM (hs : MeasurableSet s) :
    IsSelfAdjoint (indicatorCLM 𝕜 hs : Lp E 2 μ →L[𝕜] Lp E 2 μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_indicatorCLM 𝕜 hs f, coeFn_indicatorCLM 𝕜 hs g] with x hx hy
  change ⟪indicatorCLM 𝕜 hs f x, g x⟫_𝕜 = ⟪f x, indicatorCLM 𝕜 hs g x⟫_𝕜
  rw [hx, hy]
  by_cases h : x ∈ s <;> simp [h]

omit [CompleteSpace E] in
private theorem indicatorCLM_mul_eq {ι : Type*} [Countable ι] {e : ι → Set α}
    (he : ∀ i, MeasurableSet (e i)) (hs : MeasurableSet s) (h : s =ᵐ[μ] ⋃ i, e i)
    {T : Lp E 2 μ →L[𝕜] Lp E 2 μ} (hT : ∀ i, Commute T (indicatorCLM 𝕜 (he i))) :
    indicatorCLM 𝕜 hs * T = indicatorCLM 𝕜 hs * T * indicatorCLM 𝕜 hs := by
  ext1 f
  rw [← sub_eq_zero]
  change indicatorCLM 𝕜 hs (T f) - indicatorCLM 𝕜 hs (T (indicatorCLM 𝕜 hs f)) = 0
  rw [← map_sub, ← map_sub, indicatorCLM_apply_eq_zero_iff]
  -- The function `f - 1_s f` vanishes on `s`, so its image under `T` vanishes on every `e i`.
  have hvanish : ∀ᵐ x ∂μ, x ∈ s → (f - indicatorCLM 𝕜 hs f) x = 0 := by
    filter_upwards [Lp.coeFn_sub f (indicatorCLM 𝕜 hs f), coeFn_indicatorCLM 𝕜 hs f] with x h₁ h₂ hx
    rw [h₁, Pi.sub_apply, h₂, indicator_of_mem hx, sub_self]
  have hzero (i : ι) : ∀ᵐ x ∂μ, x ∈ e i → T (f - indicatorCLM 𝕜 hs f) x = 0 := by
    rw [← indicatorCLM_apply_eq_zero_iff 𝕜 (he i), ← mul_apply_eq_comp, ← (hT i).eq,
      mul_apply_eq_comp, (indicatorCLM_apply_eq_zero_iff 𝕜 (he i) _).mpr, map_zero]
    filter_upwards [hvanish, h.mem_iff] with x h₁ h₂ hx
    exact h₁ (h₂.mpr (mem_iUnion_of_mem i hx))
  filter_upwards [ae_all_iff.mpr hzero, h.mem_iff] with x h₁ h₂ hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h₂.mp hx)
  exact h₁ i hi

/-- An operator on `L²` that commutes with the multiplications by the indicators of countably many
sets commutes with the multiplication by the indicator of their union, up to a null set. -/
theorem commute_indicatorCLM_of_ae_eq_iUnion {ι : Type*} [Countable ι] {e : ι → Set α}
    (he : ∀ i, MeasurableSet (e i)) (hs : MeasurableSet s) (h : s =ᵐ[μ] ⋃ i, e i)
    {T : Lp E 2 μ →L[𝕜] Lp E 2 μ} (hT : ∀ i, Commute T (indicatorCLM 𝕜 (he i))) :
    Commute T (indicatorCLM 𝕜 hs) := by
  have hstar (i : ι) : Commute (star T) (indicatorCLM 𝕜 (he i)) := by
    simpa only
      [(isSelfAdjoint_indicatorCLM (𝕜 := 𝕜) (E := E) (he i)).star_eq] using (hT i).star_star
  have h₁ := indicatorCLM_mul_eq he hs h hT
  have h₂ := congrArg star (indicatorCLM_mul_eq he hs h hstar)
  simp only [star_mul, star_star, (isSelfAdjoint_indicatorCLM (𝕜 := 𝕜) (E := E) hs).star_eq] at h₂
  rw [Commute, SemiconjBy, h₁, h₂, mul_assoc]

/-- For disjoint sets `s` and `t` of finite nonzero measure some operator on `L²` commutes with the
multiplication by the indicator of every set disjoint from both, but not with that of `s`. -/
theorem exists_commute_indicatorCLM_of_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : Disjoint s t) (hs₀ : μ s ≠ 0) (hs₁ : μ s ≠ ∞) (ht₀ : μ t ≠ 0) (ht₁ : μ t ≠ ∞) :
    ∃ K : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ,
      (∀ ⦃e : Set α⦄ (he : MeasurableSet e), Disjoint e s → Disjoint e t →
        Commute K (indicatorCLM 𝕜 he)) ∧ ¬ Commute K (indicatorCLM 𝕜 hs) := by
  let χ₀ : Lp 𝕜 2 μ := indicatorConstLp 2 hs hs₁ 1
  let χ₁ : Lp 𝕜 2 μ := indicatorConstLp 2 ht ht₁ 1
  have hne {u : Set α} (hu : MeasurableSet u) (h₀ : μ u ≠ 0) (h₁ : μ u ≠ ∞) :
      (indicatorConstLp 2 hu h₁ 1 : Lp 𝕜 2 μ) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one,
      one_mul]
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos h₀ h₁) _).ne'
  -- The rank-one operator from the indicator of `t` to that of `s`.
  refine ⟨(innerSL 𝕜 χ₁).smulRight χ₀, fun e he hes het ↦ ?_, fun hcomm ↦ ?_⟩
  · have hχ₀ : indicatorCLM 𝕜 he χ₀ = 0 :=
      indicatorCLM_indicatorConstLp_of_disjoint 𝕜 he hs hs₁ hes 1
    have hχ₁ : indicatorCLM 𝕜 he χ₁ = 0 :=
      indicatorCLM_indicatorConstLp_of_disjoint 𝕜 he ht ht₁ het 1
    ext1 f
    have hinner : ⟪χ₁, indicatorCLM 𝕜 he f⟫_𝕜 = 0 := by
      have := (isSelfAdjoint_indicatorCLM (𝕜 := 𝕜) (E := 𝕜) (μ := μ) he).isSymmetric χ₁ f
      exact this.symm.trans (by rw [ContinuousLinearMap.coe_coe, hχ₁, inner_zero_left])
    change ⟪χ₁, indicatorCLM 𝕜 he f⟫_𝕜 • χ₀ = indicatorCLM 𝕜 he (⟪χ₁, f⟫_𝕜 • χ₀)
    rw [map_smul, hχ₀, hinner, smul_zero, zero_smul]
  · have h := DFunLike.congr_fun hcomm.eq χ₁
    change ⟪χ₁, indicatorCLM 𝕜 hs χ₁⟫_𝕜 • χ₀ = indicatorCLM 𝕜 hs (⟪χ₁, χ₁⟫_𝕜 • χ₀) at h
    rw [indicatorCLM_indicatorConstLp_of_disjoint 𝕜 hs ht ht₁ hst, inner_zero_right, zero_smul,
      map_smul, indicatorCLM_indicatorConstLp_self 𝕜 hs hs₁, eq_comm, smul_eq_zero,
      inner_self_eq_zero] at h
    exact h.elim (hne ht ht₀ ht₁) (hne hs hs₀ hs₁)

end MeasureTheory.Lp
