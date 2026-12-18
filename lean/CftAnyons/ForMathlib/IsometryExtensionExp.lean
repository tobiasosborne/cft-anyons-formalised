/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.IsometryExtension
public import CftAnyons.ForMathlib.OperatorExponential

/-!
# The exponential of an operator supported on the range of an isometry

Let `V : E → F` be an isometry and `A` an operator on `F` with `A = V (V† A V) V†`, so that `A`
lives on the range of `V`. Then `exp A = V exp (V† A V) V† + (1 - V V†)`.

## Main results

* `ContinuousLinearMap.exp_eq_of_eq_comp_comp_adjoint`: the formula above.
* `ContinuousLinearMap.adjoint_comp_exp_of_eq_comp_comp_adjoint`: `V† exp A = exp (V† A V) V†`.
* `ContinuousLinearMap.trace_exp_of_eq_comp_comp_adjoint`:
  `Tr exp A = Tr exp (V† A V) + dim F - dim E`.
-/

@[expose] public section

open NormedSpace
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {V : E →L[ℂ] F} (hV : V† ∘L V = 1)

include hV

/-- An operator living on the range of an isometry `V` exponentiates to
`V exp (V† A V) V† + (1 - V V†)`. -/
theorem exp_eq_of_eq_comp_comp_adjoint (A : F →L[ℂ] F) (hA : V ∘L (V† ∘L A ∘L V) ∘L V† = A) :
    exp A = V ∘L exp (V† ∘L A ∘L V) ∘L V† + (1 - V ∘L V†) := by
  have hleft (x : E) : (V†) (V x) = x := DFunLike.congr_fun hV x
  have hcomm : A ∘L V = V ∘L (V† ∘L A ∘L V) := by
    ext x
    have h := DFunLike.congr_fun hA (V x)
    simp only [comp_apply, hleft] at h
    simp only [comp_apply, h]
  have hrange := DFunLike.congr_fun (exp_comp_eq_comp_exp hcomm)
  have hcompl (w : F) : exp A (w - V ((V†) w)) = w - V ((V†) w) := by
    have h0 : A (w - V ((V†) w)) = (0 : ℂ) • (w - V ((V†) w)) := by
      rw [← hA]
      simp [hleft]
    rw [exp_apply_of_apply_eq_smul A _ 0 h0, exp_zero, one_smul]
  ext w
  have hw : w = V ((V†) w) + (w - V ((V†) w)) := by abel
  conv_lhs => rw [hw, map_add, hcompl]
  have h := hrange ((V†) w)
  simp only [comp_apply] at h
  simp only [h, add_apply, comp_apply, sub_apply, one_apply_eq_self]

/-- For `A` living on the range of an isometry `V`, `V† exp A = exp (V† A V) V†`. -/
theorem adjoint_comp_exp_of_eq_comp_comp_adjoint (A : F →L[ℂ] F)
    (hA : V ∘L (V† ∘L A ∘L V) ∘L V† = A) :
    V† ∘L exp A = exp (V† ∘L A ∘L V) ∘L V† := by
  have hleft (x : E) : (V†) (V x) = x := DFunLike.congr_fun hV x
  rw [exp_eq_of_eq_comp_comp_adjoint hV A hA]
  ext w
  simp [hleft]

/-- For `A` living on the range of an isometry `V`, `Tr exp A = Tr exp (V† A V) + dim F - dim E`.
-/
theorem trace_exp_of_eq_comp_comp_adjoint [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (A : F →L[ℂ] F) (hA : V ∘L (V† ∘L A ∘L V) ∘L V† = A) :
    LinearMap.trace ℂ F (exp A : F →L[ℂ] F) =
      LinearMap.trace ℂ E (exp (V† ∘L A ∘L V) : E →L[ℂ] E) +
        ((Module.finrank ℂ F : ℂ) - Module.finrank ℂ E) := by
  rw [exp_eq_of_eq_comp_comp_adjoint hV A hA, toLinearMap_add, map_add,
    trace_comp_comp_adjoint hV, trace_one_sub_comp_adjoint hV]

end ContinuousLinearMap
