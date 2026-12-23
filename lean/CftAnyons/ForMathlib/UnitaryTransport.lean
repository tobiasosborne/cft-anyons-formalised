/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OperatorExponential
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
import CftAnyons.ForMathlib.LoewnerForm

/-!
# Transport of heats and of lower bounds along a unitary

A unitary `W : E → F` is given by `W† W = 1` and `W W† = 1`. If it intertwines `A` on `E` with `B`
on `F`, then it carries the exponentials and the lower bounds of the quadratic forms.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {W : E →L[ℂ] F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}

/-- A unitary that intertwines two operators conjugates the exponentials of their multiples. -/
theorem exp_smul_eq_conj (h2 : W ∘L W† = 1) (h : B ∘L W = W ∘L A) (t : ℝ) :
    NormedSpace.exp (t • B) = W ∘L NormedSpace.exp (t • A) ∘L W† := by
  have he : NormedSpace.exp (t • B) ∘L W = W ∘L NormedSpace.exp (t • A) := by
    apply exp_comp_eq_comp_exp
    ext1 x
    have := DFunLike.congr_fun h x
    change t • B (W x) = W (t • A x)
    rw [map_smul_of_tower]
    exact congrArg (t • ·) this
  calc _ = NormedSpace.exp (t • B) ∘L (W ∘L W†) := by rw [h2]; rfl
    _ = (NormedSpace.exp (t • B) ∘L W) ∘L W† := rfl
    _ = _ := by rw [he]; rfl

/-- A lower bound for the form of `A` is a lower bound for a self-adjoint `B` that a unitary
intertwines with `A`. -/
theorem smul_one_le_of_intertwine (h1 : W† ∘L W = 1) (h2 : W ∘L W† = 1) (h : B ∘L W = W ∘L A)
    (hB : IsSelfAdjoint B) {a : ℝ} (hA : ∀ x, a * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re) :
    a • (1 : F →L[ℂ] F) ≤ B := by
  refine le_of_re_inner_le (isSelfAdjoint_real_smul a (.one _)) hB fun y ↦ ?_
  have hy : W ((W†) y) = y := DFunLike.congr_fun h2 y
  have hn : ‖(W†) y‖ = ‖y‖ := by rw [← W.norm_map_iff_adjoint_comp_self.2 h1, hy]
  have hBy : ⟪(W†) y, A ((W†) y)⟫_ℂ = ⟪y, B y⟫_ℂ := by
    rw [adjoint_inner_left]
    exact congrArg (⟪y, ·⟫_ℂ) ((DFunLike.congr_fun h ((W†) y)).symm.trans (congrArg B hy))
  have hform := hA ((W†) y)
  rw [hn, hBy] at hform
  exact (re_inner_real_smul_one_apply a y).trans_le hform

end ContinuousLinearMap
