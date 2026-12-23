/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Square integrable functions on the product with a countable set

For a measure `ν` on `α` and a countable type `ι` with the counting measure, the inner product of
`L²(α × ι)` is an integral over `α` of a sum over `ι`.

## Main results

* `MeasureTheory.memLp_two_prod_count`: for a finite measure a square summable bound that does not
  depend on the point of `α` is enough.
* `MeasureTheory.integral_prod_count`, `MeasureTheory.Integrable.tsum_prod_count`: Fubini's theorem.
* `MeasureTheory.MemLp.inner_toLp_compLpL`: the inner product of `f` with `L ∘ g`, for a bounded
  operator `L`.
-/

public section

open scoped InnerProductSpace

namespace MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {ν : Measure α}

/-- A function on `α × ι` with `‖f (t, i)‖ ≤ c i` and `∑ i, c i ^ 2 < ∞` is square integrable for
the product of a finite measure with the counting measure. -/
theorem memLp_two_prod_count {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure ν]
    {f : α × ι → E} (hf : AEStronglyMeasurable f (ν.prod .count)) {c : ι → ℝ}
    (hc : Summable fun i ↦ c i ^ 2) (h : ∀ t i, ‖f (t, i)‖ ≤ c i) :
    MemLp f 2 (ν.prod .count) := by
  have h1 : Integrable (fun p : α × ι ↦ (1 : ℝ) * c p.2 ^ 2) (ν.prod .count) :=
    (integrable_const (1 : ℝ)).mul_prod (g := fun i ↦ c i ^ 2)
      (integrable_count_iff.2 (by simpa using hc))
  refine (memLp_two_iff_integrable_sq_norm hf).2 <|
    h1.mono' (hf.norm.pow 2) (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2

/-- The integral over `α × ι` is the integral of the sums over `ι`. -/
theorem integral_prod_count {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Countable ι] [SFinite ν] {f : α × ι → E} (hf : Integrable f (ν.prod .count)) :
    ∫ p, f p ∂(ν.prod .count) = ∫ t, ∑' i, f (t, i) ∂ν := by
  rw [integral_prod f hf]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with t ht
  simp [integral_countable ht]

/-- The sums over `ι` of an integrable function on `α × ι` are integrable. -/
theorem Integrable.tsum_prod_count {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Countable ι] [SFinite ν] {f : α × ι → E}
    (hf : Integrable f (ν.prod .count)) :
    Integrable (fun t ↦ ∑' i, f (t, i)) ν := by
  refine hf.integral_prod_left.congr ?_
  filter_upwards [hf.prod_right_ae] with t ht
  simp [integral_countable ht]

section Inner

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The pointwise inner product of two square integrable functions is integrable. -/
theorem MemLp.integrable_inner_clm {β : Type*} [MeasurableSpace β] {μ : Measure β} {f : β → E}
    {g : β → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (L : F →L[𝕜] E) :
    Integrable (fun p ↦ ⟪f p, L (g p)⟫_𝕜) μ := by
  refine (L2.integrable_inner (𝕜 := 𝕜) (hf.toLp f) ((L.comp_memLp' hg).toLp _)).congr ?_
  filter_upwards [hf.coeFn_toLp, (L.comp_memLp' hg).coeFn_toLp] with p h1 h2
  rw [h1, h2, Function.comp_apply]

/-- The inner product in `L²` of `f` with a bounded operator applied to `g`. -/
theorem MemLp.inner_toLp_compLpL {β : Type*} [MeasurableSpace β] {μ : Measure β} {f : β → E}
    {g : β → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (L : F →L[𝕜] E) :
    ⟪hf.toLp f, L.compLpL 2 μ (hg.toLp g)⟫_𝕜 = ∫ p, ⟪f p, L (g p)⟫_𝕜 ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, L.coeFn_compLpL (hg.toLp g)] with p h1 h2 h3
  rw [h1, h3, h2]

end Inner

end MeasureTheory
