/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OperatorExponential
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Operators that are scalar off the range of an isometry

For an isometry `V : E → F`, an operator `D` on `E` and a scalar `c`, the operator
`V D V† + c (1 - V V†)` acts as `D` on the range of `V` and as `c` on its orthogonal complement.

## Main results

* `ContinuousLinearMap.exp_smul_isometry_block`: its exponential has the same form.
* `ContinuousLinearMap.isometry_block_nonneg`, `ContinuousLinearMap.isometry_block_le`: order
  bounds from those of `D`.
* `ContinuousLinearMap.comp_isometry_block_comm`: commutation with a unitary that `V` intertwines.
-/

@[expose] public section

open NormedSpace
open scoped InnerProduct InnerProductSpace ComplexOrder

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {V : E →L[ℂ] F}

/-- The exponential of an operator that is scalar off the range of an isometry. -/
theorem exp_smul_isometry_block (hV : V† ∘L V = 1) (D : E →L[ℂ] E) (c z : ℂ) :
    exp (z • (V ∘L D ∘L V† + c • (1 - V ∘L V†))) =
      V ∘L exp (z • D) ∘L V† + exp (z * c) • (1 - V ∘L V†) := by
  have hleft (x : E) : (V†) (V x) = x := DFunLike.congr_fun hV x
  set A := z • (V ∘L D ∘L V† + c • (1 - V ∘L V†)) with hA
  have hcomm : A ∘L V = V ∘L (z • D) := by
    ext x
    simp [hA, hleft]
  have hrange := DFunLike.congr_fun (exp_comp_eq_comp_exp hcomm)
  have hcompl (w : F) : exp A (w - V ((V†) w)) = exp (z * c) • (w - V ((V†) w)) :=
    exp_apply_of_apply_eq_smul A _ _ (by simp [hA, hleft, smul_smul])
  ext w
  have hw : w = V ((V†) w) + (w - V ((V†) w)) := by abel
  conv_lhs => rw [hw, map_add, hcompl]
  have h := hrange ((V†) w)
  simp only [comp_apply] at h
  simp only [h, add_apply, comp_apply, smul_apply, sub_apply, one_apply_eq_self]

/-- The projection off the range of an isometry is nonnegative. -/
theorem one_sub_isometry_comp_adjoint_nonneg (hV : V† ∘L V = 1) : 0 ≤ 1 - V ∘L V† := by
  have hP : IsStarProjection (V ∘L V†) := by
    refine ⟨?_, ?_⟩
    · change (V ∘L V†) ∘L (V ∘L V†) = V ∘L V†
      rw [comp_assoc, ← comp_assoc (V†), hV]
      rfl
    · rw [isSelfAdjoint_iff, star_eq_adjoint, adjoint_comp, adjoint_adjoint]
  exact hP.one_sub.nonneg

/-- An operator that is nonnegative on the range of an isometry and a nonnegative scalar off it
is nonnegative. -/
theorem isometry_block_nonneg (hV : V† ∘L V = 1) {D : E →L[ℂ] E} (hD : 0 ≤ D) {c : ℝ}
    (hc : 0 ≤ c) : 0 ≤ V ∘L D ∘L V† + (c : ℂ) • (1 - V ∘L V†) :=
  add_nonneg (nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hD).conj_adjoint V))
    (smul_nonneg (by simpa using hc) (one_sub_isometry_comp_adjoint_nonneg hV))

/-- An operator that is at most `c` on the range of an isometry and equal to `c` off it is at
most `c`. -/
theorem isometry_block_le {D : E →L[ℂ] E} {c : ℂ} (hD : D ≤ c • 1) :
    V ∘L D ∘L V† + c • (1 - V ∘L V†) ≤ c • 1 := by
  have h := (le_def.mp hD).conj_adjoint V
  rw [le_def]
  convert h using 1
  ext x
  simp only [sub_apply, add_apply, smul_apply, comp_apply, one_apply_eq_self, smul_sub, map_sub,
    map_smul]
  abel

/-- A unitary that an isometry intertwines with an operator commuting with `D` commutes with the
operator that is `D` on the range of the isometry and a scalar off it. -/
theorem comp_isometry_block_comm {S : F →L[ℂ] F} {R D : E →L[ℂ] E} (hS : S ∈ unitary (F →L[ℂ] F))
    (hR : R ∈ unitary (E →L[ℂ] E)) (hSV : S ∘L V = V ∘L R) (hRD : Commute R D) (c : ℂ) :
    S ∘L (V ∘L D ∘L V† + c • (1 - V ∘L V†)) = (V ∘L D ∘L V† + c • (1 - V ∘L V†)) ∘L S := by
  have hS' (x : F) : (S†) (S x) = x := DFunLike.congr_fun (Unitary.star_mul_self_of_mem hS) x
  have hR' (x : E) : R ((R†) x) = x := DFunLike.congr_fun (Unitary.mul_star_self_of_mem hR) x
  have hSV' (x : E) : S (V x) = V (R x) := DFunLike.congr_fun hSV x
  have hadj (x : F) : (V†) ((S†) x) = (R†) ((V†) x) := by
    simpa only [adjoint_comp, comp_apply] using DFunLike.congr_fun (congrArg adjoint hSV) x
  have hVS (x : F) : (V†) (S x) = R ((V†) x) := by
    have h := hadj (S x)
    rw [hS'] at h
    rw [h, hR']
  have hRD' (x : E) : R (D x) = D (R x) := DFunLike.congr_fun hRD.eq x
  ext x
  simp [hSV', hVS, hRD']

end ContinuousLinearMap
