/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal copies of one inner product space

A finite orthogonal family of isometries `V i : E →ₗᵢ[𝕜] F` with one domain `E` is one isometry of
`E ⊗[𝕜] EuclideanSpace 𝕜 ι`, whose range is spanned by the ranges of the `V i`.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Fintype ι]

/-- A finite orthogonal family of isometric copies of `E` in `F` gives an isometry of
`E ⊗[𝕜] EuclideanSpace 𝕜 ι` into `F` whose range is the span of the copies. -/
theorem OrthogonalFamily.exists_tensorProduct_linearIsometry {V : ι → E →ₗᵢ[𝕜] F}
    (hV : OrthogonalFamily 𝕜 (fun _ : ι ↦ E) V) :
    ∃ Φ : E ⊗[𝕜] EuclideanSpace 𝕜 ι →ₗᵢ[𝕜] F,
      (∀ x c, Φ (x ⊗ₜ[𝕜] c) = ∑ i, c i • V i x) ∧
        LinearMap.range Φ.toLinearMap = Submodule.span 𝕜 {y | ∃ i x, y = V i x} := by
  classical
  let Ψ : E ⊗[𝕜] EuclideanSpace 𝕜 ι →ₗ[𝕜] F := TensorProduct.lift <|
    LinearMap.mk₂ 𝕜 (fun x c ↦ ∑ i, c i • V i x)
      (by simp [Finset.sum_add_distrib]) (fun a x c ↦ by simp [Finset.smul_sum, smul_comm a])
      (by simp [add_smul, Finset.sum_add_distrib]) (by simp [Finset.smul_sum, mul_smul])
  have hΨ (x c) : Ψ (x ⊗ₜ[𝕜] c) = ∑ i, c i • V i x := by simp [Ψ]
  have key (ξ η) : ⟪Ψ ξ, Ψ η⟫_𝕜 = ⟪ξ, η⟫_𝕜 := by
    induction ξ with
    | add ξ ξ' h h' => rw [map_add, inner_add_left, inner_add_left, h, h']
    | tmul x c =>
      induction η with
      | add η η' h h' => rw [map_add, inner_add_right, inner_add_right, h, h']
      | tmul y d =>
        have h := hV.inner_sum (fun i ↦ c i • x) (fun i ↦ d i • y) Finset.univ
        simp only [map_smul] at h
        rw [hΨ, hΨ, h, TensorProduct.inner_tmul, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, RCLike.inner_apply]
        ring
  refine ⟨Ψ.isometryOfInner key, hΨ, le_antisymm ?_ (Submodule.span_le.2 ?_)⟩
  · change LinearMap.range Ψ ≤ _
    rw [LinearMap.range_eq_map, ← TensorProduct.span_tmul_eq_top, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨x, c, rfl⟩, rfl⟩
    rw [hΨ]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, x, rfl⟩)
  · rintro _ ⟨i, x, rfl⟩
    exact ⟨x ⊗ₜ[𝕜] EuclideanSpace.single i 1, (hΨ _ _).trans (by simp)⟩
