/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OperatorExponential
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive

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

/-- An operator whose initial operator `T† T` is a projection is a contraction. -/
theorem norm_le_one_of_adjoint_comp_eq_projection {T : E →L[ℂ] F} {P : E →L[ℂ] E}
    (hP : IsStarProjection P) (hT : T† ∘L T = P) : ‖T‖ ≤ 1 := by
  have h := norm_adjoint_comp_self T
  rw [hT] at h
  nlinarith [norm_nonneg T, hP.norm_le]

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
  refine le_def.2 (isPositive_def'.2 ⟨hB.sub (.smul (.all a) (.one _)), fun y ↦ ?_⟩)
  have hy : W ((W†) y) = y := DFunLike.congr_fun h2 y
  have hn : ‖(W†) y‖ = ‖y‖ := by
    rw [← W.norm_map_iff_adjoint_comp_self.2 h1, hy]
  have hBy : ⟪B y, y⟫_ℂ = ⟪A ((W†) y), (W†) y⟫_ℂ := by
    rw [adjoint_inner_right]
    exact congrArg (⟪·, y⟫_ℂ) ((congrArg B hy).symm.trans (DFunLike.congr_fun h ((W†) y)))
  have hform := hA ((W†) y)
  rw [hn, ← inner_conj_symm, Complex.conj_re, ← hBy] at hform
  rw [reApplyInnerSelf_apply, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, map_sub,
    inner_smul_left_eq_smul, inner_self_eq_norm_sq_to_K]
  simpa [← Complex.ofReal_pow] using hform

end ContinuousLinearMap
