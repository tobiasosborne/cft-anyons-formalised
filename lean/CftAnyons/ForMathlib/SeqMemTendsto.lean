/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limits of sequences with a prescribed set at every index

For a sequence of nonempty sets `S r` of a metrizable space, the limits of the sequences `g` with
`g r ∈ S r` are the points of which every neighbourhood meets `S r` for almost all `r`. They form a
closed set.
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] {S : ℕ → Set X}

/-- A point is the limit of a sequence with members in given nonempty sets if and only if each of
its neighbourhoods meets almost all of the sets. -/
theorem exists_seq_mem_tendsto_iff (hS : ∀ r, (S r).Nonempty) {x : X} :
    (∃ g : ℕ → X, (∀ r, g r ∈ S r) ∧ Tendsto g atTop (𝓝 x)) ↔
      ∀ U ∈ 𝓝 x, ∀ᶠ r in atTop, (S r ∩ U).Nonempty := by
  refine ⟨fun ⟨g, hg, h⟩ U hU ↦ (h.eventually_mem hU).mono fun r hr ↦ ⟨g r, hg r, hr⟩,
    fun h ↦ ?_⟩
  let _ := pseudoMetrizableSpacePseudoMetric X
  -- Take a point of `S r` whose distance to `x` is almost the least one.
  choose g hg hgx using fun r : ℕ ↦ (infDist_lt_iff (hS r)).1
    (lt_add_of_pos_right (infDist x (S r)) (Nat.one_div_pos_of_nat (α := ℝ) (n := r)))
  refine ⟨g, hg, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun r ↦ (dist_comm _ _).trans_le (hgx r).le) ?_)⟩
  rw [← add_zero (0 : ℝ)]
  refine Tendsto.add (Metric.tendsto_nhds.2 fun ε hε ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h _ (ball_mem_nhds x hε)] with r ⟨y, hy, hyx⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg infDist_nonneg]
  exact (infDist_le_dist_of_mem hy).trans_lt (mem_ball'.1 hyx)

/-- The limits of the sequences with members in given nonempty sets form a closed set. -/
theorem isClosed_setOf_exists_seq_mem_tendsto (hS : ∀ r, (S r).Nonempty) :
    IsClosed {x | ∃ g : ℕ → X, (∀ r, g r ∈ S r) ∧ Tendsto g atTop (𝓝 x)} := by
  simp only [exists_seq_mem_tendsto_iff hS]
  refine isClosed_of_closure_subset fun x hx U hU ↦ ?_
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hx V hV hxV
  exact (hy V (hV.mem_nhds hyV)).mono fun r hr ↦ hr.mono (inter_subset_inter_right _ hVU)
