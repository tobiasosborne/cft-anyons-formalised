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
of the real functional calculus on a nontrivial space. `db: strip-generator` -/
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

end CftAnyons
