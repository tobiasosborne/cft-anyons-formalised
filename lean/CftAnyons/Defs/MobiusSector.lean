/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CovariantSector
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MobiusCover

/-!
# Möbius covariant sectors and the conformal weight

A sector of a local Möbius-covariant net together with a representation of the universal covering
group of the Möbius group that implements the covariance and has positive energy. Its conformal
weight is the lowest eigenvalue of the generator of the rotations.
-/

@[expose] public section

open Set

namespace CftAnyons

open mobiusCover

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The vectors on which the rotation by `x` turns acts by `exp (2πiax)`.
`db: cover-weight-space` -/
def coverWeightSpace (V : mobiusCover →* unitary (K →L[ℂ] K)) (a : ℝ) : Submodule ℂ K where
  carrier := {ξ | ∀ x : ℝ, (V (rot x) : K →L[ℂ] K) ξ =
    Complex.exp (2 * Real.pi * a * x * Complex.I) • ξ}
  add_mem' h₁ h₂ x := by rw [map_add, h₁ x, h₂ x, smul_add]
  zero_mem' x := by simp
  smul_mem' z ξ h x := by rw [_root_.map_smul, h x, smul_comm]

/-- The defining property of the weight spaces. `db: cover-weight-space` -/
theorem mem_coverWeightSpace {V : mobiusCover →* unitary (K →L[ℂ] K)} {a : ℝ} {ξ : K} :
    ξ ∈ coverWeightSpace V a ↔ ∀ x : ℝ, (V (rot x) : K →L[ℂ] K) ξ =
      Complex.exp (2 * Real.pi * a * x * Complex.I) • ξ :=
  Iff.rfl

/-- An irreducible Möbius covariant sector with positive energy of a local Möbius-covariant net: a
locally normal family `π` of representations of the arc algebras on `K ≠ 0` which is irreducible and
on every arc unitarily equivalent to the identity, with a strongly continuous unitary representation
`V` of the universal covering group of the Möbius group that implements the covariance and has no
negative weight. That `V` exists for a given `π` is not proved here. `db: mobius-sector` -/
structure LocalMobiusNet.IsMobiusSector (A : LocalMobiusNet H)
    (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (V : mobiusCover →* unitary (K →L[ℂ] K)) :
    Prop where
  /-- The space is not zero. -/
  nontrivial : Nontrivial K
  /-- The maps are a locally normal family on all proper arcs. -/
  family : A.toCircleNet.IsLocallyNormalFamily univ π
  /-- On every arc the family is unitarily equivalent to the identity. -/
  localisable : ∀ J : ProperArc, ∃ W : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, W (π J a ξ) = a (W ξ)
  /-- Only scalars commute with all represented observables. -/
  irreducible : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1
  /-- The representation of the covering group is strongly continuous. -/
  continuous : ∀ ξ : K, Continuous fun g ↦ (V g : K →L[ℂ] K) ξ
  /-- It implements the action of the Möbius group on the observables. -/
  covariant : ∀ (g : mobiusCover) (I : ProperArc), ∀ a ∈ A.algebras I,
    (V g : K →L[ℂ] K) * π I a * star (V g : K →L[ℂ] K) =
      π (toMobius g • I) ((A.U (toMobius g) : H →L[ℂ] H) * a * star (A.U (toMobius g) : H →L[ℂ] H))
  /-- The rotations have no negative weight. -/
  positiveEnergy : ∀ a : ℝ, a < 0 → coverWeightSpace V a = ⊥

/-- The conformal weight of a representation of the covering group: the least real number whose
weight space is not zero, the lowest eigenvalue of the generator `L₀` of the rotations.
`db: conformal-weight` -/
def HasConformalWeight (V : mobiusCover →* unitary (K →L[ℂ] K)) (h : ℝ) : Prop :=
  IsLeast {a : ℝ | coverWeightSpace V a ≠ ⊥} h

/-- There is at most one conformal weight. `db: conformal-weight` -/
theorem HasConformalWeight.unique {V : mobiusCover →* unitary (K →L[ℂ] K)} {h h' : ℝ}
    (H₁ : HasConformalWeight V h) (H₂ : HasConformalWeight V h') : h = h' :=
  IsLeast.unique H₁ H₂

/-- Every weight space has finite dimension `d a`, and `∑ a, d a * exp (-ta)` converges for every
`t > 0`. For a sector this says `Tr exp (-tL₀) < ∞`. In general it is a condition on the
eigenvectors of the rotations only. `db: cover-trace-class-heat` -/
structure HasTraceClassHeat (V : mobiusCover →* unitary (K →L[ℂ] K)) : Prop where
  /-- Every weight space has finite dimension. -/
  finiteDimensional : ∀ a : ℝ, FiniteDimensional ℂ (coverWeightSpace V a)
  /-- The partition function is finite at every positive parameter. -/
  summable : ∀ t : ℝ, 0 < t →
    Summable fun a : ℝ ↦ Module.finrank ℂ (coverWeightSpace V a) * Real.exp (-(t * a))

end CftAnyons
