/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RationalVacuumNet
public import CftAnyons.Defs.TwoIntervalIndex

/-!
# Completely rational vacuum nets

The interval, covariance and heat hypotheses of L94 on the supplied vacuum net, chiral or at time
zero, with complete rationality in the form of the literature: Haag duality, split property, strong
additivity and finite two-interval index.
-/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A net `A` on the circle with rotations `Rot` and heat `X` at time one that satisfies the
interval, covariance and heat hypotheses of L94 on the supplied net. It is `IsRationalVacuumNet`
with finite two-interval index in place of charge cancellation. In the full case `A` is the
time-zero net, and the index is that of the time-zero net.

Every field is a hypothesis of L94 §1. The fields are not independent. A local Möbius-covariant net
is Haag dual by `LocalMobiusNet.isHaagDual`. In the chiral case the split property follows from the
other hypotheses by theorems of the literature, which are not used here.

The field `dynamics` ties the heat to the vacuum and to `Rot`, not to the algebras. The theorems on
the chiral and the full case ask in addition that it is the rotation group or the time evolution.
Positive energy, Möbius covariance and the identification of the sectors are not among the fields.
The implementers of the diffeomorphisms are not asked to agree with a Möbius representation on
Möbius maps.

Nontriviality is not asked: the trivial net satisfies all fields,
`trivialCircleNet_isCompletelyRationalVacuumNet`. A local Möbius-covariant net with non-commutative
arc algebras that satisfies them is the even part of the real free fermion, `exists_chiral_example`.
The module ultralocal-two-interval has an example with non-commutative arc algebras which is not a
conformal field theory.
`db: completely-rational-vacuum-net` -/
structure IsCompletelyRationalVacuumNet (A : CircleNet H) (Rot : ℝ → unitary (H →L[ℂ] H))
    (X : H →L[ℂ] H) : Prop where
  /-- `X` is a heat for the vacuum that commutes with the rotations and has finite trace at positive
  times. -/
  dynamics : NetDynamics A.vacuum Rot X
  /-- `Rot` is a rotation group of the net. -/
  rotation : A.IsRotationCovariant Rot
  /-- The net is Haag dual. -/
  haag : A.IsHaagDual
  /-- The net is strongly additive. -/
  additive : A.IsStronglyAdditive
  /-- The diffeomorphisms of the circle have projectively continuous local implementers. -/
  implementers : ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
    LocalImplementers A circleDiffeoGroup U ∧ IsProjectivelyContinuous U
  /-- The net has the split property. -/
  split : A.HasSplitProperty
  /-- The net has finite two-interval index. -/
  index : A.HasFiniteTwoIntervalIndex

/-- The trivial net with the constant rotations and the heat `1` satisfies all fields together.
`db: completely-rational-vacuum-net` -/
theorem trivialCircleNet_isCompletelyRationalVacuumNet :
    IsCompletelyRationalVacuumNet trivialCircleNet (fun _ ↦ 1) 1 where
  dynamics := trivialCircleNet_isRationalVacuumNet.dynamics
  rotation := trivialCircleNet_isRationalVacuumNet.rotation
  haag := trivialCircleNet_isRationalVacuumNet.haag
  additive := trivialCircleNet_isRationalVacuumNet.additive
  implementers := trivialCircleNet_isRationalVacuumNet.implementers
  split := trivialCircleNet_isRationalVacuumNet.split
  index := trivialCircleNet_hasFiniteTwoIntervalIndex

end CftAnyons
