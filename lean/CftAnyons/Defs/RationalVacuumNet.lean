/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChargeCancellation
public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoCopyTransition

/-!
# Rational vacuum nets

The hypotheses of the uniform inverse theorem on the supplied vacuum net, chiral or at time zero,
collected in one structure. One of the fields, `rigid`, is not a hypothesis of L94. Nets with finite
two-interval index in its place are `IsCompletelyRationalVacuumNet`, and they are rational vacuum
nets. The trivial net on `ℂ` satisfies all fields together.
-/

@[expose] public section

open ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A net `A` on the circle with rotations `Rot` and heat `X` at time one that has every property
which the uniform inverse theorem uses of the supplied net.

The field `split` is the split property as the literature and L94 state it. The constructions use
the spatial split, which follows from it and the other fields
(`CircleNet.HasSplitProperty.hasSpatialSplit`).

The field `rigid` is not a hypothesis of L94, which assumes finite two-interval index. Under the
other fields the index implies `rigid`: `IsCompletelyRationalVacuumNet.isRationalVacuumNet`, by
`CircleNet.HasFiniteTwoIntervalIndex.hasChargeCancellation`. The proof uses no positive energy and
no theorem of the literature. The converse is not claimed.

Under the other fields `rigid` is equivalent to
`CircleNet.HasLocalRigidity`, the longer property that the constructions use
(`CircleNet.hasLocalRigidity_iff_hasChargeCancellation`), so the short form assumes neither more nor
less.

The field `dynamics` ties the heat to the vacuum and to `Rot`, not to the algebras. The theorems on
the chiral and the full case ask in addition that it is the rotation group or the time evolution.

Irreducibility, inner continuity and separability of `H` are not fields, because they follow. No
relation between the implementers and `Rot` is asked. Nontriviality is not asked either: the
trivial net satisfies all fields, `trivialCircleNet_isRationalVacuumNet`. A local Möbius-covariant
net with non-commutative arc algebras that satisfies them is the even part of the real free fermion,
by `exists_chiral_example` and `IsCompletelyRationalVacuumNet.isRationalVacuumNet`. An example on an
infinite-dimensional space which is not a conformal field theory is
`exists_isRationalVacuumNet_code`. `db: rational-vacuum-net` -/
structure IsRationalVacuumNet (A : CircleNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H) :
    Prop where
  /-- `X` is a heat for the vacuum: an injective positive contraction whose fixed vectors are the
  multiples of the vacuum, with finite trace at positive times, commuting with the rotations. -/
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
  /-- The net has the split property: between the algebras of nested arcs lies a type I factor. -/
  split : A.HasSplitProperty
  /-- The net has charge cancellation: every transportable localised endomorphism has a one-sided
  conjugate. Under the other fields it follows from finite two-interval index. -/
  rigid : A.HasChargeCancellation

private theorem extendedTraceNorm_one_le_one : extendedTraceNorm (1 : ℂ →L[ℂ] ℂ) ≤ 1 := by
  refine iSup_le fun n ↦ iSup_le fun e ↦ iSup_le fun f ↦ iSup_le fun he ↦ iSup_le fun hf ↦ ?_
  have hn : n ≤ 1 := by simpa using he.linearIndependent.fintype_card_le_finrank
  have hk (k : Fin n) : ‖⟪f k, (1 : ℂ →L[ℂ] ℂ) (e k)⟫_ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans_eq ?_)
    rw [one_apply_eq_self, hf.norm_eq_one, he.norm_eq_one, one_mul]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ ↦ hk k).trans ?_
  simpa using hn

private theorem trivialCircleNet_netDynamics :
    NetDynamics trivialCircleNet.vacuum (fun _ ↦ 1) (1 : ℂ →L[ℂ] ℂ) where
  norm_vacuum := trivialCircleNet.vacuum_norm
  nonneg := zero_le_one
  le_one := le_rfl
  injective := Function.injective_id
  apply_vacuum := rfl
  eq_smul_vacuum_of_apply_eq ξ _ := by
    have h : trivialCircleNet.vacuum ≠ 0 := by
      rw [← norm_ne_zero_iff, trivialCircleNet.vacuum_norm]; exact one_ne_zero
    exact ⟨ξ / trivialCircleNet.vacuum, by rw [smul_eq_mul]; exact (div_mul_cancel₀ ξ h).symm⟩
  extendedTraceNorm_rpow_ne_top t _ := by
    rw [CFC.one_rpow]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top extendedTraceNorm_one_le_one
  rotation_comp _ := rfl

/-- The trivial net with the constant rotations and the heat `1` satisfies all fields together.
`exists_isRationalVacuumNet_code` gives an example on an infinite-dimensional space with
non-commutative arc algebras, which is not a conformal field theory. `db: rational-vacuum-net` -/
theorem trivialCircleNet_isRationalVacuumNet :
    IsRationalVacuumNet trivialCircleNet (fun _ ↦ 1) 1 where
  dynamics := trivialCircleNet_netDynamics
  rotation := trivialCircleNet_isRotationCovariant
  haag := trivialCircleNet_isHaagDual
  additive := trivialCircleNet_isStronglyAdditive
  implementers := ⟨fun _ ↦ 1, trivialCircleNet_localImplementers _,
    trivialCircleNet_isProjectivelyContinuous⟩
  split := trivialCircleNet_hasSplitProperty
  rigid := trivialCircleNet_hasChargeCancellation

end CftAnyons
