/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # Isometries induced by embeddings of Hilbert basis index sets -/

@[expose] public section

open scoped InnerProductSpace InnerProduct Topology
open ContinuousLinearMap Filter

namespace HilbertBasis

variable {ι κ E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- An embedding of Hilbert basis indices induces a linear isometry whose adjoint
annihilates the remaining basis vectors. -/
theorem exists_isometry_of_embedding (a : HilbertBasis ι ℂ E) (b : HilbertBasis κ ℂ F)
    (f : ι ↪ κ) : ∃ J : E →ₗᵢ[ℂ] F, (∀ i, J (a i) = b (f i)) ∧
      ∀ j ∉ Set.range f, (J.toContinuousLinearMap†) (b j) = 0 := by
  classical
  have h := (b.orthonormal.comp f f.injective).orthogonalFamily
  let J := h.linearIsometry.comp a.repr.toLinearIsometry
  have hJ (i : ι) : J (a i) = b (f i) := by
    simp [J, a.repr_self, LinearIsometry.toSpanSingleton_apply]
  refine ⟨J, hJ, fun j hj ↦ ?_⟩
  apply a.repr.injective
  apply lp.ext
  funext i
  rw [a.repr_apply_apply, adjoint_inner_right, map_zero]
  change ⟪J (a i), b j⟫_ℂ = 0
  rw [hJ, orthonormal_iff_ite.mp b.orthonormal, ite_eq_right (fun eq ↦ hj ⟨i, eq⟩)]

omit [CompleteSpace E] in
/-- A bijection of Hilbert basis indices induces a linear isometry equivalence. -/
theorem exists_isometryEquiv_of_equiv (a : HilbertBasis ι ℂ E) (b : HilbertBasis κ ℂ F)
    (f : ι ≃ κ) : ∃ J : E ≃ₗᵢ[ℂ] F, ∀ i, J (a i) = b (f i) := by
  classical
  have hr : Set.range (b ∘ f) = Set.range b := f.surjective.range_comp b
  have ho : Orthonormal ℂ (b ∘ f) := b.orthonormal.comp f f.injective
  have hd : ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ f))).topologicalClosure := by
    rw [hr, b.dense_span]
  refine ⟨a.repr.trans (HilbertBasis.mk ho hd).repr.symm, fun i ↦ ?_⟩
  rw [LinearIsometryEquiv.trans_apply, a.repr_self, HilbertBasis.repr_symm_single]
  exact congrFun (HilbertBasis.coe_mk ho hd) i

/-- Uniformly bounded operators that converge on a Hilbert basis converge strongly. -/
theorem tendsto_apply_of_tendsto_basis {ι κ E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (b : HilbertBasis ι ℂ E) {l : Filter κ} {A : κ → E →L[ℂ] F} {B : E →L[ℂ] F}
    {C : ℝ} (hA : ∀ j, ‖A j‖ ≤ C) (hB : ‖B‖ ≤ C)
    (h : ∀ i, Tendsto (fun j ↦ A j (b i)) l (𝓝 (B (b i)))) (x : E) :
    Tendsto (fun j ↦ A j x) l (𝓝 (B x)) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ := ε / (2 * (C + 1))
  have hC : 0 ≤ C := (norm_nonneg B).trans hB
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp (b.hasSum_repr x) δ hδ).exists
  let y := ∑ i ∈ s, b.repr x i • b i
  have hxy : ‖x - y‖ < δ := by
    simpa only [dist_eq_norm, y, norm_sub_rev] using hs
  have hy : Tendsto (fun j ↦ A j y) l (𝓝 (B y)) := by
    simp only [y, map_sum, map_smul]
    exact tendsto_finsetSum _ fun i _ ↦ (h i).const_smul _
  filter_upwards [Metric.tendsto_nhds.mp hy (2 * δ) (by positivity)] with j hj
  rw [dist_eq_norm] at hj ⊢
  calc
    ‖A j x - B x‖ = ‖A j (x - y) + (A j y - B y) - B (x - y)‖ := by
      simp only [map_sub]
      abel_nf
    _ ≤ C * ‖x - y‖ + ‖A j y - B y‖ + C * ‖x - y‖ :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((A j).le_of_opNorm_le (hA j) _) le_rfl))
        (B.le_of_opNorm_le hB _))
    _ < ε := by
      have hb₀ := mul_le_mul_of_nonneg_left hxy.le hC
      have hδ₀ : δ * (2 * (C + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith

end HilbertBasis
