/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FusionRing

/-!
# Frobenius reciprocity and the dual anti-automorphism of a fusion ring

Module `fusion-ring-duality`. The ring is not assumed to be commutative.

## Main results

* `CftAnyons.FusionRing.dual_unit`: the unit label is self-dual.
* `CftAnyons.FusionRing.N_eq_repr_mul_dual_unit`: `N x y w` is the coefficient of the unit in
  `x * y * dual w`.
* `CftAnyons.FusionRing.N_eq_N_dual_right`, `CftAnyons.FusionRing.N_eq_N_dual_left`: Frobenius
  reciprocity.
* `CftAnyons.FusionRing.dualMap_mul`: the dual map is an involutive anti-automorphism.
-/

public section

namespace CftAnyons.FusionRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] (F : FusionRing ι R)

/-- The unit label is self-dual. `module: fusion-ring-duality.dual_unit` -/
@[simp]
theorem dual_unit : F.dual F.unit = F.unit := by
  have h := F.N_unit F.unit F.unit
  rw [N_unit_left, ite_eq_left rfl] at h
  by_contra hne
  simp [Ne.symm hne] at h

/-- The multiplicity of `w` in `x * y` is the coefficient of the unit in `x * y * dual w`.
`module: fusion-ring-duality.coeff_triple` -/
theorem N_eq_repr_mul_dual_unit (x y w : ι) : (F.N x y w : ℤ) =
    F.basis.repr (F.basis x * F.basis y * F.basis (F.dual w)) F.unit := by
  rw [F.basis_mul_basis x y, Finset.sum_mul]
  simp [-nsmul_eq_mul, F.repr_unit, F.dual_involutive.injective.eq_iff]

/-- The coefficient of the unit in a triple product is cyclically invariant. -/
private theorem N_dual_cyclic (x y w : ι) : F.N x y (F.dual w) = F.N y w (F.dual x) := by
  have h := F.sum_N_mul_N x y w F.unit
  have hdual (v : ι) : w = F.dual v ↔ v = F.dual w := by
    rw [eq_comm, F.dual_involutive.eq_iff]
  simpa [N_unit, hdual] using h

/-- Frobenius reciprocity on the right. `module: fusion-ring-duality.frobenius_right` -/
theorem N_eq_N_dual_right (x y w : ι) : F.N x y w = F.N w (F.dual y) x := by
  rw [← F.N_dual w, dual_dual, ← N_dual_cyclic, dual_dual]

/-- Frobenius reciprocity on the left. `module: fusion-ring-duality.frobenius_left` -/
theorem N_eq_N_dual_left (x y w : ι) : F.N x y w = F.N (F.dual x) w y := by
  rw [← F.N_dual (F.dual x), dual_dual, N_dual_cyclic, dual_dual]

/-- The dual map is an involutive anti-automorphism of the fusion ring.
`module: fusion-ring-duality.dual_anti` -/
theorem dualMap_mul : (∀ X Y, F.dualMap (X * Y) = F.dualMap Y * F.dualMap X) ∧
    F.dualMap 1 = 1 ∧ ∀ X, F.dualMap (F.dualMap X) = X := by
  refine ⟨?_, ?_, ?_⟩
  · have key : (LinearMap.mul ℤ R).compr₂ F.dualMap =
        ((LinearMap.mul ℤ R).compl₁₂ F.dualMap F.dualMap).flip :=
      F.basis.ext fun x ↦ F.basis.ext fun y ↦ by
        simp only [LinearMap.compr₂_apply, LinearMap.mul_apply_apply, LinearMap.flip_apply,
          LinearMap.compl₁₂_apply, dualMap_basis, basis_mul_basis, map_sum, map_nsmul]
        exact Fintype.sum_equiv F.dual_involutive.toPerm _ _ fun w ↦ by simp [F.N_dual x y w]
    exact LinearMap.congr_fun₂ key
  · rw [← F.basis_unit, dualMap_basis, dual_unit]
  · have key : F.dualMap ∘ₗ F.dualMap = LinearMap.id := F.basis.ext fun x ↦ by simp
    exact LinearMap.congr_fun key

end CftAnyons.FusionRing
