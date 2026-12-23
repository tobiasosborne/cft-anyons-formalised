/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import CftAnyons.ForMathlib.HilbertBasisDiagonal

/-!
# The eigenspaces of an operator with a Hilbert basis of eigenvectors

## Main results

* `HilbertBasis.eigenspace_eq_span`: if finitely many basis vectors have the eigenvalue `μ`, they
  span the eigenspace of `μ`.
* `HilbertBasis.finrank_eigenspace`: the dimension of the eigenspace is their number.
-/

@[expose] public section

namespace HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : H →L[ℂ] H} {a : ι → ℂ}

/-- If the operator `A` is diagonal in a Hilbert basis and finitely many basis vectors have the
eigenvalue `μ`, then these vectors span the eigenspace of `μ`. -/
theorem eigenspace_eq_span (b : HilbertBasis ι ℂ H) (hA : ∀ i, A (b i) = a i • b i) {μ : ℂ}
    {s : Finset ι} (hs : ∀ i, i ∈ s ↔ a i = μ) :
    Module.End.eigenspace (A : H →ₗ[ℂ] H) μ = Submodule.span ℂ (Set.range fun i : s ↦ b i) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hx' : A x = μ • x := Module.End.mem_eigenspace_iff.mp hx
    have h (i : ι) (hi : i ∉ s) : b.repr x i = 0 := by
      have h := b.inner_apply_of_apply_eq_smul hA i x
      rw [hx', inner_smul_right, ← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero] at h
      rw [b.repr_apply_apply]
      exact h.resolve_left fun h ↦ hi ((hs i).mpr h.symm)
    rw [(b.hasSum_repr x).unique <|
      hasSum_sum_of_ne_finset_zero fun i hi ↦ by rw [h i hi, zero_smul]]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr ((hA i).trans (by rw [(hs i).mp i.2]))

/-- If the operator `A` is diagonal in a Hilbert basis and finitely many basis vectors have the
eigenvalue `μ`, then their number is the dimension of the eigenspace of `μ`. -/
theorem finrank_eigenspace (b : HilbertBasis ι ℂ H) (hA : ∀ i, A (b i) = a i • b i) {μ : ℂ}
    {s : Finset ι} (hs : ∀ i, i ∈ s ↔ a i = μ) :
    Module.finrank ℂ (Module.End.eigenspace (A : H →ₗ[ℂ] H) μ) = s.card := by
  rw [b.eigenspace_eq_span hA hs, ← Fintype.card_coe]
  exact finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)

end HilbertBasis
