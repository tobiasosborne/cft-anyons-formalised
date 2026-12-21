/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExtendedTraceNorm
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Heat of a net with rotations -/

@[expose] public section

open scoped InnerProductSpace Topology
open ContinuousLinearMap Filter NormedSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive injective heat with a unique vacuum direction, finite trace at positive
times, and rotation symmetry. `db: net-dynamics` -/
structure NetDynamics (Ω : H) (R : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H) : Prop where
  /-- The vacuum has unit norm. -/
  norm_vacuum : ‖Ω‖ = 1
  /-- The heat is positive in the operator order. -/
  nonneg : 0 ≤ X
  /-- The heat is a contraction in the operator order. -/
  le_one : X ≤ 1
  /-- The heat has no kernel. -/
  injective : Function.Injective X
  /-- The heat fixes the vacuum. -/
  apply_vacuum : X Ω = Ω
  /-- The fixed space is the vacuum line. -/
  eq_smul_vacuum_of_apply_eq : ∀ ξ, X ξ = ξ → ∃ z : ℂ, ξ = z • Ω
  /-- The heat has finite trace at each positive time. -/
  extendedTraceNorm_rpow_ne_top : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤
  /-- The rotations commute with the heat. -/
  rotation_comp : ∀ x, (R x : H →L[ℂ] H) ∘L X = X ∘L (R x : H →L[ℂ] H)

end CftAnyons
