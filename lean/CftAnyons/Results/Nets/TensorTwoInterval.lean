/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.TensorNet
import CftAnyons.Results.Nets.HeatSeparability
import CftAnyons.Results.Nets.SplitArcAlgebras
import CftAnyons.Results.Nets.TensorExpectation
import CftAnyons.Results.Nets.TensorNetRules

/-! # The two-interval index of a tensor product of nets

The inclusion of the algebra of two arcs in its dual algebra is, for the tensor product of two nets,
the tensor product of the two inclusions. So its index is finite if the two indices are.
-/

@[expose] public section

open scoped CftAnyons

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


/-- The tensor product of two completely rational nets has finite two-interval index.
`module: tensor-two-interval.main` -/
theorem IsCompletelyRationalVacuumNet.hasFiniteTwoIntervalIndex_tensor {A : CircleNet H}
    {B : CircleNet K} {R : ℝ → unitary (H →L[ℂ] H)} {S : ℝ → unitary (K →L[ℂ] K)} {X : H →L[ℂ] H}
    {Y : K →L[ℂ] K} (hA : IsCompletelyRationalVacuumNet A R X)
    (hB : IsCompletelyRationalVacuumNet B S Y) : (A.tensor B).HasFiniteTwoIntervalIndex := by
  sorry

end CftAnyons
