/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.LpFiniteCoordinates
public import CftAnyons.ForMathlib.LpReindex
public import Mathlib.Analysis.Fourier.AddCircle

/-! # The coordinate Bloch transform -/

@[expose] public section

open scoped lp

namespace MeasureTheory.Lp

local notation "Circle1" => AddCircle (1 : ℝ)
local notation "haar" => (@AddCircle.haarAddCircle 1 (by infer_instance))

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

private noncomputable def cycleIndex (e : ℤ ≃ ρ × ℤ) := e.trans
  (Equiv.prodCongr (Equiv.refl ρ) (Equiv.neg ℤ))

/-- Reindex by a residue and period, reverse the period index, and apply the inverse
period-one Fourier transform in each coordinate. -/
@[no_expose] noncomputable def blochTransform (e : ℤ ≃ ρ × ℤ) :
    ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] Lp (EuclideanSpace ℂ ρ) 2 haar :=
  (LinearIsometryEquiv.ofSurjective
    (lp.reindexIsometry (cycleIndex e) (cycleIndex e).injective)
    (lp.reindexIsometry_surjective (cycleIndex e))).trans
      (Lp.vectorBasis haar fourierBasis).repr.symm

/-- A site vector becomes a single coordinate times the character of the negative period. -/
theorem coeFn_blochTransform_single (e : ℤ ≃ ρ × ℤ) (x : ℤ) :
    blochTransform e (lp.single 2 x 1) =ᵐ[haar] fun t : Circle1 ↦
      EuclideanSpace.single (e x).1 (fourier (-(e x).2) t) := by
  change (Lp.vectorBasis haar fourierBasis).repr.symm
    (lp.reindexIsometry (cycleIndex e) (cycleIndex e).injective (lp.single 2 x 1)) =ᵐ[haar] _
  rw [lp.reindexIsometry_single, HilbertBasis.repr_symm_single]
  refine (Lp.coeFn_vectorBasis haar fourierBasis (cycleIndex e x)).trans ?_
  have h : (fourierBasis (T := 1) (-(e x).2) : Circle1 → ℂ) =ᵐ[haar] fourier (-(e x).2) := by
    rw [coe_fourierBasis]
    exact coeFn_fourierLp 2 _
  filter_upwards [h] with t ht
  change EuclideanSpace.single (e x).1 (fourierBasis (-(e x).2) t) = _
  rw [ht]

end MeasureTheory.Lp
