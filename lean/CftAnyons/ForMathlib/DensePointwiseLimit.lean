/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Linarith

/-!
# Pointwise convergence from a dense set

An eventually uniform distance estimate extends pointwise convergence to a constant
from a dense set to the whole space.
-/

@[expose] public section

open Filter
open scoped Topology

/-- An eventually uniformly Lipschitz family that tends to a constant on a dense set
tends to the same constant everywhere. -/
theorem Dense.tendsto_nhds_const_of_eventually_dist_le {ι X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {l : Filter ι} {s : Set X} (hs : Dense s)
    {f : ι → X → Y} {y : Y} {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ᶠ i in l, ∀ x x', dist (f i x) (f i x') ≤ K * dist x x')
    (h : ∀ x ∈ s, Tendsto (fun i ↦ f i x) l (𝓝 y)) (x : X) :
    Tendsto (fun i ↦ f i x) l (𝓝 y) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hpos : 0 < K + 1 := by linarith
  obtain ⟨x', hx', hdist⟩ := hs.exists_dist_lt x (div_pos (half_pos hε) hpos)
  have hclose : K * dist x x' < ε / 2 := by
    have h := (lt_div_iff₀ hpos).mp hdist
    nlinarith [dist_nonneg (x := x) (y := x')]
  filter_upwards [hbound, Metric.tendsto_nhds.1 (h x' hx') (ε / 2) (half_pos hε)] with i hi hxi
  have := (dist_triangle (f i x) (f i x') y).trans
    (add_le_add_left (hi x x') _)
  linarith
