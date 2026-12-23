/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.TensorNet

/-! # The reflected net is completely rational if the net is

The reflection of the circle fixes the point at infinity and conjugates the rotation by `x` turns to
the rotation by `-x` turns and orientation-preserving diffeomorphisms to such diffeomorphisms.
-/

@[expose] public section

open Set OnePoint

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


/-- If a net with rotations `Rot` and heat `X` satisfies the interval, covariance and heat
hypotheses of L94, then so does the reflected net with the rotations `x ↦ Rot (-x)` and the same
heat. `module: reflected-net.main` -/
theorem IsCompletelyRationalVacuumNet.reflect {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (h : IsCompletelyRationalVacuumNet A Rot X) :
    IsCompletelyRationalVacuumNet A.reflect (fun x ↦ Rot (-x)) X := by
  sorry

end CftAnyons
