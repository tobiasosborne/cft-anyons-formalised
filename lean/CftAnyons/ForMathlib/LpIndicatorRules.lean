/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.LpIndicatorCLM

/-! # Rules for the multiplication by the indicator of a set on `Lp`

Complements and unions of sets, positive measure, and composition with a measure preserving map. On
`L²` the operator is a star projection.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}

section general

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The operator of the empty set is zero. -/
@[simp] theorem indicatorCLM_empty :
    (indicatorCLM 𝕜 .empty : Lp E p μ →L[𝕜] Lp E p μ) = 0 := by
  ext1 f
  exact (indicatorCLM_apply_eq_zero_iff 𝕜 _ f).mpr (.of_forall fun _ h ↦ h.elim)

/-- The operator of the complement is the complementary operator. -/
theorem indicatorCLM_compl (hs : MeasurableSet s) :
    (indicatorCLM 𝕜 hs.compl : Lp E p μ →L[𝕜] Lp E p μ) = 1 - indicatorCLM 𝕜 hs := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_indicatorCLM 𝕜 hs.compl f, coeFn_indicatorCLM 𝕜 hs f,
    Lp.coeFn_sub f (indicatorCLM 𝕜 hs f)] with x h₁ h₂ h₃
  change _ = (f - indicatorCLM 𝕜 hs f) x
  rw [h₁, h₃, Pi.sub_apply, h₂, indicator_compl, Pi.sub_apply]

/-- The operator of a union, by inclusion and exclusion. -/
theorem indicatorCLM_union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (indicatorCLM 𝕜 (hs.union ht) : Lp E p μ →L[𝕜] Lp E p μ) =
      indicatorCLM 𝕜 hs + indicatorCLM 𝕜 ht - indicatorCLM 𝕜 hs * indicatorCLM 𝕜 ht := by
  have h := (indicatorCLM_mul_indicatorCLM (E := E) (p := p) (μ := μ) 𝕜 hs.compl ht.compl).trans
    (indicatorCLM_congr 𝕜 _ (hs.union ht).compl (by rw [compl_union]))
  rw [indicatorCLM_compl 𝕜 hs, indicatorCLM_compl 𝕜 ht, indicatorCLM_compl 𝕜 (hs.union ht)] at h
  rw [← sub_sub_cancel 1 (indicatorCLM 𝕜 (hs.union ht)), ← h]
  noncomm_ring

/-- On a finite measure the operator of a set of nonzero measure is not zero. -/
theorem indicatorCLM_ne_zero [IsFiniteMeasure μ] [Nontrivial E] (hs : MeasurableSet s)
    (h : μ s ≠ 0) : (indicatorCLM 𝕜 hs : Lp E p μ →L[𝕜] Lp E p μ) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  intro h0
  have h1 := (indicatorCLM_apply_eq_zero_iff 𝕜 hs (Lp.const p μ c)).mp (by rw [h0]; rfl)
  refine h (measure_eq_zero_iff_ae_notMem.mpr ?_)
  filter_upwards [h1, Lp.coeFn_const (p := p) (μ := μ) c] with x hx hc' hxs
  exact hc (hc'.symm.trans (hx hxs))

/-- Composition with a measure preserving map takes the operator of a set to that of its
preimage. -/
theorem compMeasurePreserving_indicatorCLM {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {g : β → α} (hg : MeasurePreserving g ν μ) (hs : MeasurableSet s) (f : Lp E p μ) :
    compMeasurePreserving g hg (indicatorCLM 𝕜 hs f) =
      indicatorCLM 𝕜 (hg.measurable hs) (compMeasurePreserving g hg f) := by
  apply Lp.ext
  filter_upwards [coeFn_compMeasurePreserving (indicatorCLM 𝕜 hs f) hg,
    hg.quasiMeasurePreserving.ae (coeFn_indicatorCLM 𝕜 hs f), coeFn_compMeasurePreserving f hg,
    coeFn_indicatorCLM 𝕜 (hg.measurable hs) (compMeasurePreserving g hg f)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄, Function.comp_apply, h₂]
  by_cases hx : g x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem (mem_preimage.mpr hx), h₃, Function.comp_apply]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt mem_preimage.mp hx)]

end general

variable (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- On `L²` the multiplication by an indicator is a star projection. -/
theorem isStarProjection_indicatorCLM (hs : MeasurableSet s) :
    IsStarProjection (indicatorCLM 𝕜 hs : Lp E 2 μ →L[𝕜] Lp E 2 μ) where
  isIdempotentElem := by
    rw [IsIdempotentElem, indicatorCLM_mul_indicatorCLM]
    exact indicatorCLM_congr 𝕜 _ _ (by rw [inter_self])
  isSelfAdjoint := isSelfAdjoint_indicatorCLM hs

end MeasureTheory.Lp
