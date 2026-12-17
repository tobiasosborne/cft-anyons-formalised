/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingSpace
public import CftAnyons.Results.Fusion.RingLocality
public import CftAnyons.Results.Fusion.RingRotation

/-!
# The punctured ring as a cyclic Hamiltonian system

Module `lattice-annulus`. On the Hilbert space of the punctured ring the rotation `U` is unitary.
The operators `B_[j]` of a self-adjoint bond `B` form a family over the sites `ZMod M` that is
self-adjoint, shift covariant and commuting on disjoint arcs. These are the hypotheses of the
results on an abstract cyclic Hamiltonian. If `ω • inverseTwist z a' = 𝟙`, then `U ^ M = ω`.

That `Center.inverseTwist` is the inverse of the ribbon twist of the centre is not proved here and
not used.

## Main results

* `CategoryTheory.Center.ring_setting`: the rotation and the family of rotated bonds.
* `CategoryTheory.Center.ringOp_ringRotation_pow`: the full turn is the scalar `ω`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

variable (z : Center C) (hz : z.2.IsUnitary) (a' Y Y' : C) [ExactPairing z.1 a']
  [IsStandard z.1 a'] [ExactPairing Y Y'] [IsStandard Y Y']

include hz

/-- The rotation is unitary on the Hilbert space of the ring.
`module: lattice-annulus.setting` -/
theorem ringOp_ringRotation_mem_unitary (M : ℕ) :
    ringOp a' (ringRotation z Y Y' M).toLinearMap ∈
      unitary (RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M) := by
  have h : star (ringOp a' (ringRotation z Y Y' M).toLinearMap) =
      ringOp a' (ringRotation z Y Y' M).symm.toLinearMap := by
    have key (f g : z.1 ⟶ tensorPow Y M) : traceForm a' ((ringRotation z Y Y' M).symm f) g =
        traceForm a' f (ringRotation z Y Y' M g) := by
      rw [← traceForm_ringRotation z hz a' Y Y' M, LinearEquiv.apply_symm_apply]
    exact ((ContinuousLinearMap.eq_adjoint_iff _ _).2 key).symm
  rw [Unitary.mem_iff, h, ← ringOp_comp, ← ringOp_comp]
  constructor <;> ext f
  · exact (ringRotation z Y Y' M).symm_apply_apply f
  · exact (ringRotation z Y Y' M).apply_symm_apply f

/-- The operator `B_[j]` of a self-adjoint bond is self-adjoint.
`module: lattice-annulus.setting` -/
theorem isSelfAdjoint_ringOp_arcOp {k n M : ℕ} (h : k + n = M) (j : ℤ)
    {B : tensorPow Y k ⟶ tensorPow Y k} (hB : B† = B) :
    IsSelfAdjoint (ringOp a' (arcOp z Y Y' h j B)) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  have e := traceForm_arcOp z hz a' Y Y' h j B f g
  rwa [hB] at e

/-- On the Hilbert space of the punctured ring the rotation `U` is unitary. The operators `B_[j]` of
a self-adjoint bond `B` form a family `b` over `ZMod M` that is self-adjoint, satisfies
`b (j + 1) U = U b j`, and commutes on disjoint arcs.
`module: lattice-annulus.setting` -/
theorem ring_setting {k n M : ℕ} [NeZero M] (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k)
    (hB : B† = B) :
    ringOp a' (ringRotation z Y Y' M).toLinearMap ∈
      unitary (RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M) ∧
    ∃ b : ZMod M → RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M,
      (∀ j : ℤ, b j = ringOp a' (arcOp z Y Y' h j B)) ∧ (∀ j, IsSelfAdjoint (b j)) ∧
      (∀ j, b (j + 1) * ringOp a' (ringRotation z Y Y' M).toLinearMap =
        ringOp a' (ringRotation z Y Y' M).toLinearMap * b j) ∧
      ∀ i j, Disjoint (cyclicArc M k i) (cyclicArc M k j) → Commute (b i) (b j) := by
  refine ⟨ringOp_ringRotation_mem_unitary z hz a' Y Y' M, ?_⟩
  have hb (j : ℤ) : ringOp a' (arcOp z Y Y' h ((j : ZMod M).val : ℤ) B) =
      ringOp a' (arcOp z Y Y' h j B) :=
    congrArg (ringOp a') (arcOp_eq_of_intCast_eq z hz a' Y Y' h (by simp) B)
  refine ⟨fun j ↦ ringOp a' (arcOp z Y Y' h (j.val : ℤ) B), hb,
    fun j ↦ isSelfAdjoint_ringOp_arcOp z hz a' Y Y' h _ hB, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := ZMod.intCast_surjective j
    have e := hb (j + 1)
    rw [Int.cast_add, Int.cast_one] at e
    refine (congrArg (· * _) e).trans (Eq.trans ?_ (congrArg (_ * ·) (hb j)).symm)
    exact congrArg (ringOp a') (arcOp_add_one_comp z Y Y' h j B)
  · rw [commute_iff_eq, ← ringOp_mul, ← ringOp_mul]
    refine congrArg (ringOp a') (commute_arcOp z hz a' Y Y' h h _ _ B B ?_).eq
    simpa using hij

/-- If `ω • inverseTwist z a' = 𝟙`, then the full turn `U ^ M` is the scalar `ω`.
`module: lattice-annulus.twist` -/
theorem ringOp_ringRotation_pow (M : ℕ) (hM : 0 < M) (ω : ℂ) (hω : ω • inverseTwist z a' = 𝟙 z.1) :
    ringOp a' (ringRotation z Y Y' M).toLinearMap ^ M = ω • 1 := by
  rw [← ringOp_toLinearMap_pow]
  have key (f : z.1 ⟶ tensorPow Y M) : (ringRotation z Y Y' M ^ M) f = ω • f := by
    conv_rhs => rw [← inverseTwist_comp_ringRotation_pow z hz a' Y Y' M hM f]
    rw [← Linear.smul_comp, hω, Category.id_comp]
  exact ContinuousLinearMap.ext key

end CategoryTheory.Center
