/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The standard basis of ℓ², and extensionality on a Hilbert basis -/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

/-- The standard Hilbert basis of the square-summable functions on an index set. -/
def ell2Basis (ι : Type*) : HilbertBasis ι ℂ (lp (fun _ : ι ↦ ℂ) 2) :=
  .ofRepr (LinearIsometryEquiv.refl ℂ _)

/-- The standard basis vectors are the indicator functions of the points. -/
theorem ell2Basis_apply {ι : Type*} [DecidableEq ι] (i : ι) :
    ell2Basis ι i = lp.single 2 i (1 : ℂ) :=
  ((ell2Basis ι).repr_symm_single i).symm

/-- Two vectors of the standard basis are orthogonal unit vectors. -/
theorem inner_ell2Basis {ι : Type*} [DecidableEq ι] (i j : ι) :
    ⟪ell2Basis ι i, ell2Basis ι j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 (ell2Basis ι).orthonormal i j

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Two bounded operators that agree on a Hilbert basis are equal. -/
theorem _root_.HilbertBasis.ext_clm [NormedAddCommGroup F] [NormedSpace ℂ F]
    (b : HilbertBasis ι ℂ E) {S T : E →L[ℂ] F} (h : ∀ i, S (b i) = T (b i)) : S = T := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) ?_
  rintro _ ⟨i, rfl⟩
  exact h i

/-- Two bounded operators have orthogonal ranges if their values on two Hilbert bases are
orthogonal. -/
theorem _root_.HilbertBasis.inner_eq_zero_of_basis {κ G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) (f : E →L[ℂ] G) (g : F →L[ℂ] G)
    (h : ∀ i j, ⟪f (b i), g (c j)⟫_ℂ = 0) (x : E) (y : F) : ⟪f x, g y⟫_ℂ = 0 := by
  have h₁ (i : ι) : innerSL ℂ (f (b i)) ∘L g = 0 := c.ext_clm fun j ↦ h i j
  have h₂ : innerSL ℂ (g y) ∘L f = 0 := b.ext_clm fun i ↦
    inner_eq_zero_symm.1 (DFunLike.congr_fun (h₁ i) y)
  exact inner_eq_zero_symm.1 (DFunLike.congr_fun h₂ x)

end CftAnyons
