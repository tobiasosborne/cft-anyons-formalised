/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The log-resolvent of a positive contraction -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The value at a positive contraction of `x ↦ (1 - Real.log x)⁻¹` with value `0` at `x = 0`.
The scalar function is continuous away from `± exp 1`, including at zero where
`Real.log x = Real.log |x|` tends to `-∞` as `x` approaches zero through nonzero values.
At `± exp 1` the scalar value is `0` by `inv_zero`. The real functional calculus returns the
junk operator `0` if `X` is non-self-adjoint or the function is discontinuous on its real
spectrum. For a self-adjoint `X` with neither pole in its spectrum, including a positive
contraction, the calculus applies. `db: log-resolvent` -/
noncomputable def logResolvent (X : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (fun x : ℝ ↦ if x = 0 then 0 else (1 - Real.log x)⁻¹) X

/-- The log-resolvent at the zero operator. `db: log-resolvent` -/
@[simp] theorem logResolvent_zero : logResolvent (0 : H →L[ℂ] H) = 0 := by
  simp [logResolvent]

end CftAnyons
