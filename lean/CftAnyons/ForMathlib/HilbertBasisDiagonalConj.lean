/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HilbertBasisDiagonal
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Injectivity and isometric conjugation of operators diagonal in a Hilbert basis -/

@[expose] public section

open scoped InnerProduct

namespace HilbertBasis

variable {ι κ E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A diagonal operator without zero entries is injective. -/
theorem injective_of_apply_eq_smul (b : HilbertBasis ι ℂ E) {A : E →L[ℂ] E} {a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) (hA : ∀ i, A (b i) = a i • b i) : Function.Injective A := by
  classical
  refine (injective_iff_map_eq_zero A).2 fun x hx ↦ b.repr.injective (lp.ext (funext fun i ↦ ?_))
  have h := b.inner_apply_of_apply_eq_smul hA i x
  rw [hx, inner_zero_right, eq_comm, mul_eq_zero, or_iff_right (ha i)] at h
  rw [b.repr_apply_apply, h, map_zero]
  rfl

/-- Let an isometry send the basis `a` into the basis `b` along `f`, and let its adjoint annihilate
the other vectors of `b`. Conjugation with it extends a diagonal operator by zero. -/
theorem conj_isometry_apply_eq_smul [CompleteSpace E] [CompleteSpace F]
    (a : HilbertBasis ι ℂ E) (b : HilbertBasis κ ℂ F) {f : ι → κ} {J : E →ₗᵢ[ℂ] F}
    (hJ : ∀ i, J (a i) = b (f i))
    (hJ' : ∀ j ∉ Set.range f, (J.toContinuousLinearMap†) (b j) = 0)
    {X : E →L[ℂ] E} {c : κ → ℂ} (hX : ∀ i, X (a i) = c (f i) • a i)
    (hc : ∀ j ∉ Set.range f, c j = 0) (j : κ) :
    (J.toContinuousLinearMap ∘L X ∘L J.toContinuousLinearMap†) (b j) = c j • b j := by
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    have h : (J.toContinuousLinearMap†) (b (f i)) = a i := by
      rw [← hJ]
      exact DFunLike.congr_fun (LinearIsometry.adjoint_comp_self J) (a i)
    simp [h, hX, hJ]
  · simp [hJ' j hj, hc j hj]

end HilbertBasis
