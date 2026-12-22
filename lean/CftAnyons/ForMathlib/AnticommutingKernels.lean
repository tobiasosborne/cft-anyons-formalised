/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import CftAnyons.ForMathlib.StarProjectionInf
import Mathlib.Tactic.NoncommRing

/-!
# Common kernels of anticommuting operators

Let `b i` be operators on a Hilbert space with the relations of annihilation operators:
`b i b j + b j b i = 0` and `b i b j† + b j† b i = δᵢⱼ`. The projection of a vector `y` onto the
common kernel of the `b i` loses at most `∑ ‖b i y‖ ^ 2` of the square of the norm. If all but
finitely many `b i` have a common nonzero vector in their kernels, then so do all.
-/

@[expose] public section

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

variable {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The relations of a family of annihilation operators. -/
structure IsAnnihilatorFamily (b : ι → F →L[ℂ] F) : Prop where
  /-- The operators anticommute. -/
  anticomm : ∀ i j, b i * b j + b j * b i = 0
  /-- An operator and its adjoint have anticommutator one. -/
  mul_adjoint_self : ∀ i, b i * adjoint (b i) + adjoint (b i) * b i = 1
  /-- An operator anticommutes with the adjoints of the others. -/
  mul_adjoint : ∀ i j, i ≠ j → b i * adjoint (b j) + adjoint (b j) * b i = 0

namespace IsAnnihilatorFamily

variable {b : ι → F →L[ℂ] F} (hb : IsAnnihilatorFamily b)

include hb

/-- A subfamily satisfies the same relations. -/
theorem comp {κ : Type*} {g : κ → ι} (hg : Function.Injective g) :
    IsAnnihilatorFamily fun k ↦ b (g k) :=
  ⟨fun _ _ ↦ hb.anticomm _ _, fun _ ↦ hb.mul_adjoint_self _,
    fun _ _ h ↦ hb.mul_adjoint _ _ (hg.ne h)⟩

/-- The square of each operator is zero. -/
theorem mul_self (i : ι) : b i * b i = 0 := by
  have h := hb.anticomm i i
  rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at h

/-- The operator `1 - b† b` maps into the kernel of `b`. -/
private theorem mul_compl (i : ι) : b i * (1 - adjoint (b i) * b i) = 0 := by
  linear_combination (norm := noncomm_ring) -(hb.mul_adjoint_self i) * b i +
    adjoint (b i) * hb.mul_self i

private theorem compl_comm {i j : ι} (hij : i ≠ j) :
    b i * (1 - adjoint (b j) * b j) = (1 - adjoint (b j) * b j) * b i := by
  linear_combination (norm := noncomm_ring) -(hb.mul_adjoint i j hij) * b j +
    adjoint (b j) * hb.anticomm i j

private theorem norm_sq_eq (i : ι) (y : F) :
    ‖y‖ ^ 2 = ‖(1 - adjoint (b i) * b i) y‖ ^ 2 + ‖b i y‖ ^ 2 := by
  set q := 1 - adjoint (b i) * b i with hq
  have h₀ : adjoint (b i) (b i (q y)) = 0 := by
    rw [← mul_apply_eq_comp (b i), hb.mul_compl, zero_apply, map_zero]
  have hy : y = q y + adjoint (b i) (b i y) := by simp [hq]
  have h₁ : ⟪q y, adjoint (b i) (b i y)⟫_ℂ = 0 := by
    rw [adjoint_inner_right, ← mul_apply_eq_comp (b i), hb.mul_compl, zero_apply, inner_zero_left]
  have h₂ : ⟪y, y⟫_ℂ = ⟪q y, q y⟫_ℂ + ⟪b i y, b i y⟫_ℂ := by
    rw [← adjoint_inner_right (b i) y]
    nth_rw 2 [hy]
    rw [inner_add_right, add_left_inj]
    nth_rw 1 [hy]
    rw [inner_add_left, inner_eq_zero_symm.1 h₁, add_zero]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), h₂, map_add]

private theorem exists_finset (S : Finset ι) (y : F) : ∃ z : F, (∀ i ∈ S, b i z = 0) ∧
    (∀ w, (∀ i ∈ S, b i w = 0) → ⟪w, z⟫_ℂ = ⟪w, y⟫_ℂ) ∧
    ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 + ∑ i ∈ S, ‖b i y‖ ^ 2 ∧ ∀ i, b i y = 0 → b i z = 0 := by
  classical
  induction S using Finset.induction_on generalizing y with
  | empty => exact ⟨y, by simp⟩
  | insert j S hj ih =>
    set q := 1 - adjoint (b j) * b j with hq
    obtain ⟨z, h₁, h₂, h₃, h₄⟩ := ih (q y)
    have hqj : b j (q y) = 0 := DFunLike.congr_fun (hb.mul_compl j) y
    have hqi {i} (hi : i ≠ j) : b i (q y) = q (b i y) := DFunLike.congr_fun (hb.compl_comm hi) y
    refine ⟨z, Finset.forall_mem_insert _ _ _ |>.2 ⟨h₄ j hqj, h₁⟩, fun w hw ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · obtain ⟨hw₁, hw₂⟩ := Finset.forall_mem_insert _ _ _ |>.1 hw
      rw [h₂ w hw₂, hq, sub_apply, inner_sub_right, mul_apply_eq_comp, adjoint_inner_right, hw₁]
      simp
    · have hle : ∑ i ∈ S, ‖b i (q y)‖ ^ 2 ≤ ∑ i ∈ S, ‖b i y‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [hqi (ne_of_mem_of_not_mem hi hj), hb.norm_sq_eq j (b i y)]
        exact le_add_of_nonneg_right (sq_nonneg _)
      rw [Finset.sum_insert hj, hb.norm_sq_eq j y]
      linarith
    · by_cases hij : i = j
      · exact h₄ i (hij ▸ hqj)
      · exact h₄ i (by rw [hqi hij, hi, map_zero])

/-- The projection `z` of a vector `y` onto the common kernel of a family of annihilation operators
satisfies `‖y‖ ^ 2 ≤ ‖z‖ ^ 2 + C`, where `C` bounds the finite sums of the `‖b i y‖ ^ 2`. -/
theorem exists_norm_sq_le {y : F} {C : ℝ} (hC : ∀ S : Finset ι, ∑ i ∈ S, ‖b i y‖ ^ 2 ≤ C) :
    ∃ z : F, (∀ i, b i z = 0) ∧ (∀ w, (∀ i, b i w = 0) → ⟪w, z⟫_ℂ = ⟪w, y⟫_ℂ) ∧
      ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 + C := by
  let K (S : Finset ι) : Submodule ℂ F := ⨅ i ∈ S, LinearMap.ker (b i).toLinearMap
  have hmem (S : Finset ι) (x : F) : x ∈ K S ↔ ∀ i ∈ S, b i x = 0 := by simp [K]
  have hmem' (x : F) : x ∈ ⨅ S, K S ↔ ∀ i, b i x = 0 := by
    simp only [Submodule.mem_iInf, hmem]
    exact ⟨fun h i ↦ h {i} i (by simp), fun h _ i _ ↦ h i⟩
  have hcl (S : Finset ι) : IsClosed (K S : Set F) := by
    simp only [K, Submodule.coe_iInf]
    exact isClosed_biInter fun i _ ↦ (b i).isClosed_ker
  have hcl' : IsClosed ((⨅ S, K S : Submodule ℂ F) : Set F) := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter hcl
  have := fun S ↦ (hcl S).completeSpace_coe
  have := hcl'.completeSpace_coe
  have hlim := Submodule.starProjection_tendsto_iInf K
    (fun S T hST x hx ↦ (hmem S x).2 fun i hi ↦ (hmem T x).1 hx i (Finset.mem_of_subset hST hi)) y
  refine ⟨(⨅ S, K S).starProjection y, (hmem' _).1 (Submodule.starProjection_apply_mem _ y),
    fun w hw ↦ ?_, ?_⟩
  · rw [← sub_eq_zero, ← inner_sub_right, ← neg_sub, inner_neg_right, neg_eq_zero]
    exact Submodule.inner_right_of_mem_orthogonal ((hmem' w).2 hw)
      (Submodule.sub_starProjection_mem_orthogonal y)
  · refine ge_of_tendsto ((hlim.norm.pow 2).add_const C) (Eventually.of_forall fun S ↦ ?_)
    obtain ⟨z, h₁, h₂, h₃, -⟩ := hb.exists_finset S y
    have hz : (K S).starProjection y = z := by
      refine Submodule.eq_starProjection_of_mem_orthogonal ((hmem S z).2 h₁)
        ((Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_)
      rw [inner_sub_right, h₂ w ((hmem S w).1 hw), sub_self]
    rw [hz]
    linarith [hC S]

/-- If all but finitely many of the operators have a common nonzero vector in their kernels, then so
do all of them. -/
theorem exists_ne_zero (S : Finset ι) {x : F} (hx : x ≠ 0) (h : ∀ i ∉ S, b i x = 0) :
    ∃ x' : F, x' ≠ 0 ∧ ∀ i, b i x' = 0 := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => exact ⟨x, hx, fun i ↦ h i (by simp)⟩
  | insert j S _ ih =>
    by_cases hj : b j x = 0
    · refine ih hx fun i hi ↦ ?_
      by_cases hij : i = j
      · rwa [hij]
      · exact h i (by simp [hij, hi])
    · refine ih hj fun i hi ↦ ?_
      by_cases hij : i = j
      · exact hij ▸ DFunLike.congr_fun (hb.mul_self i) x
      · have := DFunLike.congr_fun (hb.anticomm i j) x
        simpa [h i (by simp [hij, hi])] using this

end IsAnnihilatorFamily
