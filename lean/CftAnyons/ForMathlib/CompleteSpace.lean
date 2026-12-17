/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Completeness of finite-dimensional complex normed spaces

`FiniteDimensional.completeSpace` cannot be an instance, because the scalar field does not occur in
its conclusion. Its special case for `ℂ` can be made a local instance, so that the adjoint is
available from `[FiniteDimensional ℂ E]` alone. As `CompleteSpace E` is a proposition, the local
instance agrees definitionally with any other.
-/

public section

/-- A finite-dimensional complex normed space is complete. Use it with `attribute [local instance]`
in a file about finite-dimensional complex spaces. -/
theorem FiniteDimensional.completeSpace_complex (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E
