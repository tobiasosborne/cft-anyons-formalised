/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LogResolvent
public import Mathlib.LinearAlgebra.LinearPMap

/-! # Strip generators as partial linear maps -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The strip generator from the graph of `v ↦ (L v, v - L v)` for `L = logResolvent X`.
The domain is the range of `L`. When `L` is noninjective, the graph construction returns the
zero map on that domain as a junk value, including when `L` is itself the junk operator `0`
of the real functional calculus on a nontrivial space. An isolated spectral point at either
`exp 1` or `-exp 1` also makes `L` noninjective, and the calculus uses `log |x|` on negative
spectrum, so the scalar operators `-1/2` and `1/2` on `ℂ` give the same log-resolvent.
`db: strip-generator` -/
noncomputable def stripGenerator (X : H →L[ℂ] H) : H →ₗ.[ℂ] H :=
  (LinearMap.range ((logResolvent X).toLinearMap.prod
    (LinearMap.id - (logResolvent X).toLinearMap))).toLinearPMap

/-- The domain of the strip generator is the range of its log-resolvent. `db: strip-generator` -/
theorem stripGenerator_domain (X : H →L[ℂ] H) :
    (stripGenerator X).domain = LinearMap.range (logResolvent X).toLinearMap := by
  rw [stripGenerator, Submodule.toLinearPMap_domain, ← LinearMap.range_comp, LinearMap.fst_prod]

/-- Membership in the domain of the strip generator. `db: strip-generator` -/
theorem mem_stripGenerator_domain {X : H →L[ℂ] H} {x : H} :
    x ∈ (stripGenerator X).domain ↔ ∃ v, logResolvent X v = x := by
  rw [stripGenerator_domain]
  rfl

/-- The strip generator has the prescribed graph when the log-resolvent is injective.
`db: strip-generator` -/
theorem stripGenerator_graph {X : H →L[ℂ] H} (h : Function.Injective (logResolvent X)) :
    (stripGenerator X).graph = LinearMap.range ((logResolvent X).toLinearMap.prod
      (LinearMap.id - (logResolvent X).toLinearMap)) := by
  refine Submodule.toLinearPMap_graph_eq _ ?_
  rintro _ ⟨v, rfl⟩ hv
  have : v = 0 := (injective_iff_map_eq_zero _).1 h v hv
  simp [this]

/-- The strip generator sends `L v` to `v - L v` when `L` is injective.
`db: strip-generator` -/
theorem stripGenerator_apply {X : H →L[ℂ] H} (h : Function.Injective (logResolvent X))
    (v : H) (hv : logResolvent X v ∈ (stripGenerator X).domain) :
    stripGenerator X ⟨logResolvent X v, hv⟩ = v - logResolvent X v := by
  have hg : (logResolvent X v, v - logResolvent X v) ∈ (stripGenerator X).graph := by
    rw [stripGenerator_graph h]
    exact ⟨v, rfl⟩
  obtain ⟨⟨_, _⟩, rfl, he⟩ := (LinearPMap.mem_graph_iff _).1 hg
  exact he

end CftAnyons
