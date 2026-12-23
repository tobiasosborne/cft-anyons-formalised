/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Virasoro
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The growth of the Virasoro operators

Module `virasoro-growth`. Let the operators `L n` on a space with inner product satisfy the Virasoro
relations, let `L n` be adjoint to `L (-n)`, and let the space be spanned by eigenvectors of `L 0`
with eigenvalues of nonnegative real part. Then `‖L n v‖ ^ 2` grows at most like `|n| ^ 3`.
-/

public section

namespace CftAnyons

attribute [local instance] LieRing.ofAssociativeRing

/-- For every `v` the squares `‖L n v‖ ^ 2` are bounded by a multiple of `(1 + |n|) ^ 3`. The
exponent is that of the central term. `module: virasoro-growth.main` -/
theorem IsVirasoro.exists_norm_sq_le {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {L : ℤ → Module.End ℂ D} {c : ℂ} (hL : IsVirasoro ℂ L (c • (1 : Module.End ℂ D)))
    (hadj : ∀ n v w, inner ℂ (L n v) w = inner ℂ v (L (-n) w))
    (hpos : ∀ (E : ℂ) (v : D), v ≠ 0 → L 0 v = E • v → 0 ≤ E.re)
    (hspan : ⨆ E : ℂ, Module.End.eigenspace (L 0) E = ⊤) (v : D) :
    ∃ C : ℝ, ∀ n : ℤ, ‖L n v‖ ^ 2 ≤ C * (1 + |(n : ℝ)|) ^ 3 := by
  sorry

end CftAnyons
