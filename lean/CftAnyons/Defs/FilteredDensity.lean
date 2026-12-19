/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Complex.Basic

/-! # Filtered densities on a ring -/

@[expose] public section

namespace CftAnyons

/-- The filtered density on the coarse ring, formed by summing the real Laurent coefficients
against the fine family and multiplying by `a`. The fine site is explicitly
`2 * (j.val : ZMod (2 * N)) + (l : ZMod (2 * N))`. It is independent of the integer
representative for `j`, since a change by a multiple of `N` becomes a change by a multiple
of `2 * N` after doubling. `db: filtered-density` -/
noncomputable def filteredDensity (N : ℕ) [NeZero N] {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄]
    (a : ℝ) (W : LaurentPolynomial ℝ) (U : ZMod (2 * N) → 𝔄) (j : ZMod N) : 𝔄 :=
  (a : ℂ) • W.coeff.sum fun l w ↦
    (w : ℂ) • U (2 * (j.val : ZMod (2 * N)) + (l : ZMod (2 * N)))

/-- The coefficient sum for a filtered density. `db: filtered-density` -/
theorem filteredDensity_eq (N : ℕ) [NeZero N] {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄]
    (a : ℝ) (W : LaurentPolynomial ℝ) (U : ZMod (2 * N) → 𝔄) (j : ZMod N) :
    filteredDensity N a W U j = (a : ℂ) • ∑ l ∈ W.coeff.support,
      (W.coeff l : ℂ) • U (2 * (j.val : ZMod (2 * N)) + (l : ZMod (2 * N))) := rfl

end CftAnyons
