/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Lattice

/-! # One selection for countably many errors

At every stage `i` let a nonempty compact set and countably many continuous nonnegative errors on it
be given. If every finite set of the errors can be made eventually small by some choice of points,
then one choice of points makes all errors tend to zero. The choice minimises, at every stage, a
weighted sum of the truncated errors. Nothing is assumed of the filter.
-/

@[expose] public section

open Filter
open scoped Topology

/-- Let `Q i` be nonempty compact sets and `e i k` countably many nonnegative errors, continuous on
`Q i`. If for every finite set of errors and every `ε > 0` there are points of the `Q i` at which
these errors are eventually below `ε`, then there are points of the `Q i` along which every error
tends to zero. The filter `l` is arbitrary. -/
theorem exists_forall_tendsto_zero_of_finset_approx {ι κ : Type*} [Countable κ] {l : Filter ι}
    {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] {Q : ∀ i, Set (Z i)}
    (hQ : ∀ i, IsCompact (Q i)) (hne : ∀ i, (Q i).Nonempty) {e : ∀ i, κ → Z i → ℝ}
    (he : ∀ i k, ContinuousOn (e i k) (Q i)) (h0 : ∀ i k, ∀ z ∈ Q i, 0 ≤ e i k z)
    (h : ∀ (s : Finset κ) (ε : ℝ), 0 < ε → ∃ z : ∀ i, Z i, (∀ i, z i ∈ Q i) ∧
      ∀ᶠ i in l, ∀ k ∈ s, e i k (z i) < ε) :
    ∃ y : ∀ i, Z i, (∀ i, y i ∈ Q i) ∧ ∀ k, Tendsto (fun i ↦ e i k (y i)) l (𝓝 0) := by
  have := Encodable.ofCountable κ
  obtain ⟨w, hw, c, hc, -⟩ := posSumOfEncodable one_pos κ
  let F (i : ι) (z : Z i) : ℝ := ∑' k, w k * min 1 (e i k z)
  have hterm {i : ι} {z : Z i} (hz : z ∈ Q i) (k : κ) :
      0 ≤ w k * min 1 (e i k z) ∧ w k * min 1 (e i k z) ≤ w k :=
    ⟨mul_nonneg (hw k).le (le_min zero_le_one (h0 i k z hz)),
      mul_le_of_le_one_right (hw k).le (min_le_left _ _)⟩
  have hsum {i : ι} {z : Z i} (hz : z ∈ Q i) : Summable fun k ↦ w k * min 1 (e i k z) :=
    hc.summable.of_nonneg_of_le (fun k ↦ (hterm hz k).1) fun k ↦ (hterm hz k).2
  have hF (i : ι) : ContinuousOn (F i) (Q i) :=
    continuousOn_tsum
      (fun k ↦ continuousOn_const.mul (ContinuousOn.inf continuousOn_const (he i k)))
      hc.summable fun k z hz ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hterm hz k).1]
        exact (hterm hz k).2
  choose y hy hmin using fun i ↦ (hQ i).exists_isMinOn (hne i) (hF i)
  have hF0 : Tendsto (fun i ↦ F i (y i)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hcpos : 0 ≤ c := hc.nonneg fun k ↦ (hw k).le
    have hδ : 0 < ε / (2 * (c + 1)) := by positivity
    obtain ⟨s, hs⟩ := ((tendsto_order.mp (tendsto_tsum_compl_atTop_zero w)).2 _
      (half_pos hε)).exists
    obtain ⟨z, hz, hzs⟩ := h s _ hδ
    filter_upwards [hzs] with i hi
    rw [Real.dist_0_eq_abs, abs_of_nonneg (tsum_nonneg fun k ↦ (hterm (hy i) k).1)]
    refine (isMinOn_iff.mp (hmin i) (z i) (hz i)).trans_lt ?_
    have h1 : ∑ k ∈ s, w k * min 1 (e i k (z i)) ≤ c * (ε / (2 * (c + 1))) := by
      refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (hi k hk).le) (hw k).le).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_hasSum s (fun k _ ↦ (hw k).le) hc) hδ.le
    have h2 : c * (ε / (2 * (c + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h3 : ∑' k : {k // k ∉ s}, w k * min 1 (e i k (z i)) ≤ ∑' k : {k // k ∉ s}, w k :=
      ((hsum (hz i)).subtype _).tsum_le_tsum (fun k ↦ (hterm (hz i) k).2) (hc.summable.subtype _)
    have h4 := (hsum (hz i)).sum_add_tsum_subtype_compl s
    change ∑' k, w k * min 1 (e i k (z i)) < ε
    linarith
  refine ⟨y, hy, fun k ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(tendsto_order.mp hF0).2 (w k * min 1 ε) (mul_pos (hw k) (by positivity))]
    with i hi
  rw [Real.dist_0_eq_abs, abs_of_nonneg (h0 i k _ (hy i))]
  have hk := lt_of_mul_lt_mul_left
    (((hsum (hy i)).le_tsum k fun k' _ ↦ (hterm (hy i) k').1).trans_lt hi) (hw k).le
  by_contra! hge
  exact hk.not_ge (min_le_min_left 1 hge)
