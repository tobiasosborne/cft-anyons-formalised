/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingHamiltonian
public import CftAnyons.Defs.RingSpace
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# The annulus operator of the punctured ring

The operator of a lattice annulus of height `t` and twisting by `l` cells, on the Hilbert space of
the punctured ring.

## Main definitions

* `CategoryTheory.Center.annulusOp`: the operator `exp (-t D) U ^ l`, with the generator `D` of
  `ringGenerator` and the rotation `U`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open NormedSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The annulus operator `exp (-t D) U ^ l` of the punctured ring, with the generator `D` of the
heat and the rotation `U`. `db: annulus-operator` -/
noncomputable def annulusOp (z : Center C) (a' Y Y' : C) [ExactPairing z.1 a'] [ExactPairing Y Y']
    {k n M : ℕ} (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k) (v t : ℝ) (l : ℤ) :
    RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M :=
  exp ((-t : ℂ) • ringOp a' (ringGenerator z Y Y' h B v)) *
    ringOp a' (ringRotation z Y Y' M ^ l).toLinearMap

end CategoryTheory.Center
