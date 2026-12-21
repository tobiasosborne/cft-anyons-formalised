/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The off-block part of a bounded operator
-/

@[expose] public section

open ContinuousLinearMap Module

namespace CftAnyons

/-- The off-block part of an operator with respect to two families of puncture projections.

`db: puncture-off-diagonal` -/
def punctureOffDiagonal {ι : Type*} [Fintype ι] {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P : ι → E →L[ℂ] E) (P' : ι → F →L[ℂ] F) (Y : E →L[ℂ] F) : E →L[ℂ] F :=
  Y - ∑ i, P' i ∘L Y ∘L P i

end CftAnyons
