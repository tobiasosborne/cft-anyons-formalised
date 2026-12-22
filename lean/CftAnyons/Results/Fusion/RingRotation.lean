/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingRotation
public import CftAnyons.Results.Fusion.BendFullTurn
public import CftAnyons.Results.Fusion.BendUnitary
public import CftAnyons.Results.Fusion.NestedBlockBend

/-!
# The rotation of the punctured ring

Module `ring-rotation-power`. Let `z = (a, e)` be an object of the centre with unitary half-braiding
and `Y` a site with a standard dual. The inverse of the rotation `U` of `M` cells bends one cell
round the puncture, and its power `U⁻ᵐ` bends the block `Y^m` of the first `m` cells
(`NestedBlockBend`). For `m = M` the whole target is bent, which is precomposition with the inverse
twist.

## Main results

* `CategoryTheory.Center.traceForm_ringRotation`: the rotation preserves the trace form.
* `CategoryTheory.Center.inverseTwist_comp_ringRotation_pow`: the full turn `U^M` is inverse to
  precomposition with the inverse twist.
* `CategoryTheory.Center.ringRotation_centre_comp`: the rotation commutes with endomorphisms of `z`
  in the centre.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The regrouping `Y^n ⊗ Y ≅ Y^(n+1)` in the rotation. -/
private def snocIso (Y : C) (n : ℕ) : tensorPow Y n ⊗ Y ≅ tensorPow Y (n + 1) :=
  whiskerLeftIso (tensorPow Y n) (ρ_ Y).symm ≪≫ tensorPowIso Y (n := 1) rfl

private theorem snocIso_isUnitary (Y : C) (n : ℕ) : (snocIso Y n).IsUnitary :=
  ((DaggerMonoidal.rightUnitor_isUnitary Y).symm.whiskerLeft _).trans
    (tensorPowIso_isUnitary Y (n := 1) rfl)

private theorem ringRotation_symm_eq (z : Center C) (Y Y' : C) [ExactPairing Y Y'] (n : ℕ)
    (f : z.1 ⟶ tensorPow Y (n + 1)) : (ringRotation z Y Y' (n + 1)).symm f =
      bend ℂ z Y Y' (tensorPow Y n) f ≫ (snocIso Y n).hom :=
  ringRotation_succ_symm_apply z Y Y' n f

/-- The rotation preserves the trace form. `module: ring-rotation-power.isometry` -/
theorem traceForm_ringRotation (z : Center C) (hz : z.2.IsUnitary) (a' Y Y' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ)
    (f g : z.1 ⟶ tensorPow Y M) :
    traceForm a' (ringRotation z Y Y' M f) (ringRotation z Y Y' M g) = traceForm a' f g := by
  cases M with
  | zero => rfl
  | succ n =>
    have h (f g : z.1 ⟶ tensorPow Y (n + 1)) : traceForm a' ((ringRotation z Y Y' (n + 1)).symm f)
        ((ringRotation z Y Y' (n + 1)).symm g) = traceForm a' f g := by
      rw [ringRotation_symm_eq, ringRotation_symm_eq, traceForm_comp_hom a' (snocIso_isUnitary Y n)]
      exact (bend_unitary z hz a' Y Y' (tensorPow Y n)).2 f g
    simpa using (h (ringRotation z Y Y' (n + 1) f) (ringRotation z Y Y' (n + 1) g)).symm

/-- The rotation commutes with endomorphisms of `z` in the centre.
`module: ring-rotation-power.source` -/
theorem ringRotation_centre_comp (z : Center C) (hz : z.2.IsUnitary) (Y Y' : C) [ExactPairing Y Y']
    [IsStandard Y Y'] (M : ℕ) (h : z ⟶ z) (f : z.1 ⟶ tensorPow Y M) :
    ringRotation z Y Y' M (h.f ≫ f) = h.f ≫ ringRotation z Y Y' M f := by
  cases M with
  | zero => rfl
  | succ n =>
    rw [← LinearEquiv.eq_symm_apply, ringRotation_symm_eq]
    have e := bend_centre_comp z hz Y Y' (tensorPow Y n) (ringRotation z Y Y' (n + 1) f) h
    refine Eq.trans ?_ (congrArg (· ≫ _) e).symm
    rw [Category.assoc, ← ringRotation_symm_eq, LinearEquiv.symm_apply_apply]

/-- The full turn `U^M` is inverse to precomposition with the inverse twist: `(U^M f) τ_z = f`.
`module: ring-rotation-power.power` -/
theorem inverseTwist_comp_ringRotation_pow (z : Center C) (hz : z.2.IsUnitary) (a' Y Y' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ)
    (_hM : 0 < M) (f : z.1 ⟶ tensorPow Y M) :
    inverseTwist z a' ≫ (ringRotation z Y Y' M ^ M) f = f := by
  let := tensorPowExactPairing Y Y' M
  have := isStandard_tensorPowExactPairing Y Y' M
  have h := ringRotation_symm_pow_apply z hz Y Y' (Nat.add_zero M) (Nat.zero_add M)
    ((ringRotation z Y Y' M ^ M) f)
  have e : (tensorPowIso Y (Nat.add_zero M)) = ρ_ (tensorPow Y M) :=
    Iso.ext (tensorPowIso_zero_right Y _)
  rw [tensorPowIso_zero, e] at h
  have h₁ : ((ringRotation z Y Y' M).symm ^ M) ((ringRotation z Y Y' M ^ M) f) = f := by
    change ((ringRotation z Y Y' M)⁻¹ ^ M) ((ringRotation z Y Y' M ^ M) f) = f
    rw [← mul_apply_eq_comp, inv_pow, inv_mul_cancel, one_apply_eq_self]
  exact (bend_tensorUnit z hz a' (tensorPow Y M) (dualPow Y' M) _).symm.trans (h.symm.trans h₁)

end CategoryTheory.Center
