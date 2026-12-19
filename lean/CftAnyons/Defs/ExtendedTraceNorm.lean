/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # The extended trace norm between inner product spaces of any dimension -/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace CftAnyons

/-- The extended trace norm of a bounded operator between complex inner product spaces:
the supremum, in `ℝ≥0∞`, of the finite sums `∑ k, ‖⟪f k, T (e k)⟫‖` over orthonormal
families `e` in the domain and `f` in the codomain. `db: extended-trace-norm` -/
noncomputable def extendedTraceNorm {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : H →L[ℂ] K) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → K) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ k, ‖⟪f k, T (e k)⟫_ℂ‖ₑ

end CftAnyons
