/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.LocalRigidity
public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.SpatialArcRepresentations
public import CftAnyons.Defs.TwoCopyTransition

/-!
# Rational vacuum nets

The hypotheses of the uniform inverse theorem on the supplied vacuum net, chiral or at time zero,
collected in one structure. Three of the fields are conclusions of theorems of the literature on
the nets of the theorem, and one is an instance of a general theorem on von Neumann algebras. The
docstring of the structure says which. The trivial net on `ℂ` satisfies all fields together.
-/

@[expose] public section

open ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A net `A` on the circle with rotations `Rot` and heat `X` at time one that has every property
which the uniform inverse theorem uses of the supplied net.

The fields `split`, `spatial` and `rigid` are not hypotheses of L94. They are conclusions of
theorems on the nets of L94, which derive them from the split property, type III factors and
complete rationality. Those derivations use the positive-energy structure of the source and are on
paper only. The field `tomita` is an instance of the commutation theorem for tensor products of
von Neumann algebras. It restricts no net, and it goes once that theorem is in Lean.

Irreducibility, inner continuity and separability of `H` are not fields, because they follow. No
relation between the implementers and `Rot` is asked. Nontriviality is not asked either: the
trivial net satisfies all fields, `trivialCircleNet_isRationalVacuumNet`, and is the only example
in Lean. `db: rational-vacuum-net` -/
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
  /-- The algebras of two arcs with disjoint closures are spatially split. For the nets of L94
  this is the conclusion of a theorem, from the split property and type III factors. -/
  split : A.HasSpatialSplit
  /-- The commutation theorem holds for two copies of the algebra of the complement of the arc
  between `-1/128` and `1/128` turns. This is an instance of a general theorem and restricts no
  net. -/
  tomita : A.HasTomitaAt (.ofTurnIoo (-(1 / 128)) (1 / 128) (by norm_num) (by norm_num))
  /-- Locally normal representations of an arc algebra on `H` are unitarily equivalent to the
  identity representation. For the nets of L94 this is the conclusion of a theorem, from type III
  factors. -/
  spatial : A.HasSpatialArcRepresentations
  /-- The net has local rigidity. For the nets of L94 this is the conclusion of a theorem, from
  complete rationality. -/
  rigid : A.HasLocalRigidity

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

/-- The trivial net with the constant rotations and the heat `1` satisfies all fields together. It
is the only example in Lean. `db: rational-vacuum-net` -/
theorem trivialCircleNet_isRationalVacuumNet :
    IsRationalVacuumNet trivialCircleNet (fun _ ↦ 1) 1 where
  dynamics := trivialCircleNet_netDynamics
  rotation := trivialCircleNet_isRotationCovariant
  haag := trivialCircleNet_isHaagDual
  additive := trivialCircleNet_isStronglyAdditive
  implementers := ⟨fun _ ↦ 1, trivialCircleNet_localImplementers _,
    trivialCircleNet_isProjectivelyContinuous⟩
  split := trivialCircleNet_hasSpatialSplit
  tomita := trivialCircleNet_hasTomitaAt _
  spatial := trivialCircleNet_hasSpatialArcRepresentations
  rigid := trivialCircleNet_hasLocalRigidity

end CftAnyons
