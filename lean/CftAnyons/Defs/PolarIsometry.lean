/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The polar isometry

For an isometry `U : K → H` and a projection `Q` on `H` close to the range of `U`, the isometric
part of the polar decomposition of `Q ∘L U` is an isometry from `K` into the range of `Q`.

## Main definitions

* `CftAnyons.polarIsometry`: the operator `Q U (U† Q U) ^ (-1 / 2)`.
-/

@[expose] public section

open scoped InnerProduct

namespace CftAnyons

/-- The polar isometry `Q U X ^ (-1 / 2)` with `X = U† Q U` of an isometry `U : K → H` and a
projection `Q` on `H`. The power is the real power `CFC.rpow` of the continuous functional calculus.
It has the intended meaning when `X` is invertible. `db: polar-isometry` -/
noncomputable def polarIsometry {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : K →L[ℂ] H) (Q : H →L[ℂ] H) : K →L[ℂ] H :=
  Q ∘L U ∘L (U† ∘L Q ∘L U) ^ (-(1 / 2) : ℝ)

end CftAnyons
