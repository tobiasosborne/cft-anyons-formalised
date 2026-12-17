/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.NonnegMatrixEigenvalue
public import CftAnyons.Results.Fusion.Duality

/-!
# Uniqueness of the Frobenius–Perron dimension

Module `fpdim-unique`. Existence of a Frobenius–Perron dimension is not proved.

## Main results

* `CftAnyons.FusionRing.isFPDim_of_nonneg`: a ring homomorphism to `ℝ` that is nonnegative on the
  basis is a Frobenius–Perron dimension.
* `CftAnyons.FusionRing.IsFPDim.unique`: there is at most one Frobenius–Perron dimension.
* `CftAnyons.FusionRing.IsFPDim.apply_dual`: it is invariant under duality.
* `CftAnyons.FusionRing.IsFPDim.one_le`: it is at least `1` on the basis.
-/

public section

namespace CftAnyons.FusionRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] {F : FusionRing ι R}

/-- If `χ` is nonnegative on the basis then `χ x * χ (dual x)` is at least `1`. -/
private theorem one_le_mul_dual {χ : R →+* ℝ} (h : ∀ x, 0 ≤ χ (F.basis x)) (x : ι) :
    1 ≤ χ (F.basis x) * χ (F.basis (F.dual x)) := by
  rw [← map_mul, basis_mul_basis, map_sum]
  refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun w _ ↦ ?_) (Finset.mem_univ F.unit))
  · simp [N_unit]
  · rw [map_nsmul]
    exact nsmul_nonneg (h w) _

/-- A ring homomorphism to `ℝ` that is nonnegative on the basis is positive on it, so it is a
Frobenius–Perron dimension. `module: fpdim-unique.nonneg_pos` -/
theorem isFPDim_of_nonneg (χ : R →+* ℝ) (h : ∀ x, 0 ≤ χ (F.basis x)) : F.IsFPDim χ := fun x ↦
  (h x).lt_of_ne' fun h0 ↦ by simpa [h0] using one_le_mul_dual h x |>.trans_lt' zero_lt_one

namespace IsFPDim

variable {d d' : R →+* ℝ}

/-- Any real character is bounded by a Frobenius–Perron dimension on the basis. -/
private theorem apply_le (hd : F.IsFPDim d) (χ : R →+* ℝ) (x : ι) :
    χ (F.basis x) ≤ d (F.basis x) := by
  have key (ψ : R →+* ℝ) (z : ι) :
      ∑ w, (F.N x z w : ℝ) * ψ (F.basis w) = ψ (F.basis x) * ψ (F.basis z) := by
    rw [← map_mul, basis_mul_basis, map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [map_nsmul, nsmul_eq_mul]
  refine (Real.le_norm_self _).trans <| Matrix.norm_le_of_mulVec_eq_smul
    (A := .of fun z w ↦ (F.N x z w : ℝ)) (u := fun w ↦ χ (F.basis w))
    (fun _ _ ↦ Nat.cast_nonneg _) hd (funext (key d)) (fun h0 ↦ ?_) (funext (key χ))
  simpa using congrFun h0 F.unit

/-- A fusion ring has at most one Frobenius–Perron dimension. `module: fpdim-unique.unique` -/
theorem unique (hd : F.IsFPDim d) (hd' : F.IsFPDim d') : d = d' :=
  F.ringHom_ext fun x ↦ le_antisymm (hd'.apply_le d x) (hd.apply_le d' x)

/-- The Frobenius–Perron dimension is invariant under duality. `module: fpdim-unique.dual` -/
theorem apply_dual (hd : F.IsFPDim d) (x : ι) : d (F.basis (F.dual x)) = d (F.basis x) := by
  obtain ⟨h_mul, h_one, -⟩ := F.dualMap_mul
  let d' : R →+* ℝ :=
    { toFun X := d (F.dualMap X)
      map_one' := by rw [h_one, map_one]
      map_mul' X Y := by rw [h_mul, map_mul, mul_comm]
      map_zero' := by simp
      map_add' X Y := by simp }
  have hd' (y : ι) : d' (F.basis y) = d (F.basis (F.dual y)) :=
    congrArg d (F.dualMap_basis y)
  rw [← hd', hd.unique (d' := d') fun y ↦ hd' y ▸ hd _]

/-- The Frobenius–Perron dimension is at least `1` on the basis. `module: fpdim-unique.ge_one` -/
theorem one_le (hd : F.IsFPDim d) (x : ι) : 1 ≤ d (F.basis x) := by
  have h := one_le_mul_dual (fun y ↦ (hd y).le) x
  rw [hd.apply_dual, ← sq] at h
  exact (one_le_sq_iff₀ (hd x).le).1 h

end IsFPDim

end CftAnyons.FusionRing
