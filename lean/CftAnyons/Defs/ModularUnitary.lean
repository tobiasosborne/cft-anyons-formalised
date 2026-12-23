/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StripUnitary
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-! # The modular unitaries of a closed real subspace

Let `P` be the real orthogonal projection onto a closed real subspace `K` of a complex Hilbert
space. Its complex-linear part is `X = (P - i P i) / 2`, with `0 ≤ X ≤ 1`. If `K` is standard, then
`X` and `1 - X` are injective, and `((1 - X) / X) ^ (i t)` is the modular unitary of `K` at time
`t`. For the real projections `P` and `Q` onto `K` and `i K` the operator `R = P + Q` of Rieffel and
Van Daele (Pacific J. Math. 69 (1977), Definition 2.1) is `2 X`. -/

@[expose] public section

open Complex ContinuousLinearMap
open scoped ClosedSubmodule

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complex-linear part `(P - i P i) / 2` of the real orthogonal projection `P` onto a closed
real subspace. `db: real-projection-linear-part` -/
noncomputable def realProjLinearPart (K : ClosedSubmodule ℝ H) : H →L[ℂ] H where
  toFun x := (2⁻¹ : ℝ) • (K.toSubmodule.starProjection x -
    I • K.toSubmodule.starProjection (I • x))
  map_add' x y := by simp only [smul_add, map_add]; module
  map_smul' c x := by
    have hI (y : H) : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
    have hc (y : H) : c • y = c.re • y + c.im • I • y := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
    have hIc (r : ℝ) (y : H) : I • r • y = r • I • y := smul_comm I r y
    simp only [RingHom.id_apply, hc, smul_add, smul_sub, map_add, map_smul, hIc, hI, map_neg,
      smul_neg]
    module
  cont := by fun_prop

/-- The modular unitary `((1 - X) / X) ^ (i t)` of a standard subspace, where `X` is the
complex-linear part of the real projection onto it. `db: modular-unitary` -/
noncomputable def modularUnitary (K : StandardSubspace H) (t : ℝ) : H →L[ℂ] H :=
  stripUnitary (1 - realProjLinearPart K.toClosedSubmodule) (-t) *
    stripUnitary (realProjLinearPart K.toClosedSubmodule) t

end CftAnyons
