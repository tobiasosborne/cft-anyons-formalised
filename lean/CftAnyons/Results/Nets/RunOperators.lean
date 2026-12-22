/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.RunOperator
import CftAnyons.ForMathlib.HilbertBasisEmbedding

/-! # Operators on the words of a set of bins

A run operator acts as `o` on the words on `A` when the letters off `A` are fixed. It is supported
on `A`, it is unitary if `o` is, its norm is at most that of `o`, and it is compatible with
adjoints. -/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

open Classical in
/-- With the letters of `w` off `A` fixed, the words on `A` give an isometry, and in its range every
run operator acts as `o`. -/
theorem exists_isometry_onRun {ν β 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] (B : HilbertBasis (ν → β) ℂ 𝒟) (A : Set ν) (w : ν → β) :
    ∃ f : lp (fun _ : A → β ↦ ℂ) 2 →ₗᵢ[ℂ] 𝒟,
      (∀ u, f (lp.single 2 u 1) = B (fun j ↦ if h : j ∈ A then u ⟨j, h⟩ else w j)) ∧
      ∀ (o : lp (fun _ : A → β ↦ ℂ) 2 →L[ℂ] lp (fun _ : A → β ↦ ℂ) 2)
        (ξ : lp (fun _ : A → β ↦ ℂ) 2), onRun B A o (f ξ) = f (o ξ) := by
  obtain ⟨U, hU, hO⟩ := exists_unitary_onRun B A
  obtain ⟨f, hf, -⟩ := (ell2Basis (A → β)).exists_isometry_of_embedding B
    ⟨fun u j ↦ if h : j ∈ A then u ⟨j, h⟩ else w j, fun u v h ↦ funext fun j ↦ by
      simpa using congrFun h j⟩
  change ∀ u, f (ell2Basis _ u) = B (fun j ↦ if h : j ∈ A then u ⟨j, h⟩ else w j) at hf
  refine ⟨f, fun u ↦ by rw [← ell2Basis_apply, hf], fun o ξ ↦ ?_⟩
  have key (ξ : lp (fun _ : A → β ↦ ℂ) 2) : U (f ξ) =
      HilbertTensor.tmul ξ (ell2Basis _ fun j : {j // j ∉ A} ↦ w j) := by
    refine DFunLike.congr_fun ((ell2Basis (A → β)).ext_clm
      (S := U.toLinearIsometry.toContinuousLinearMap ∘L f.toContinuousLinearMap)
      (T := HilbertTensor.tmul.flip (ell2Basis _ fun j : {j // j ∉ A} ↦ w j)) fun u ↦ ?_) ξ
    change U (f (ell2Basis _ u)) = HilbertTensor.tmul (ell2Basis _ u) _
    rw [hf, hU]
    congr 2
    · exact congrArg _ (funext fun j ↦ by simp)
    · funext j; simp [j.2]
  apply U.injective
  rw [hO, key, key, HilbertTensor.map_tmul, one_apply_eq_self]

/-- The same rule with the standard basis: a word that agrees with `w` off `A` is the image of its
restriction to `A`. -/
theorem exists_isometry_onRun_ell2Basis {ν β 𝒟 : Type*} [NormedAddCommGroup 𝒟]
    [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] (B : HilbertBasis (ν → β) ℂ 𝒟) (A : Set ν)
    (w : ν → β) : ∃ f : lp (fun _ : A → β ↦ ℂ) 2 →ₗᵢ[ℂ] 𝒟,
      (∀ v : ν → β, (∀ j ∉ A, v j = w j) → f (ell2Basis _ fun j : A ↦ v j) = B v) ∧
      ∀ (o : lp (fun _ : A → β ↦ ℂ) 2 →L[ℂ] lp (fun _ : A → β ↦ ℂ) 2)
        (ξ : lp (fun _ : A → β ↦ ℂ) 2), onRun B A o (f ξ) = f (o ξ) := by
  classical
  obtain ⟨f, hf, h⟩ := exists_isometry_onRun B A w
  refine ⟨f, fun v hv ↦ ?_, h⟩
  rw [ell2Basis_apply]
  refine (Eq.trans ?_ (hf fun j : A ↦ v j)).trans (congrArg B (funext fun j ↦ ?_))
  · congr!
  · by_cases hj : j ∈ A
    · simp [hj]
    · simp [hj, hv j hj]

/-- A run operator is supported on its set of bins. -/
theorem isBinSupportedOn_onRun {ν β 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] (B : HilbertBasis (ν → β) ℂ 𝒟) (A : Set ν)
    (o : lp (fun _ : A → β ↦ ℂ) 2 →L[ℂ] lp (fun _ : A → β ↦ ℂ) 2) :
    IsBinSupportedOn B A (onRun B A o) :=
  ⟨fun u v ↦ ⟪ell2Basis _ u, o (ell2Basis _ v)⟫_ℂ, fun w w' ↦ inner_onRun B A o w w'⟩

/-- Taking run operators is compatible with adjoints. -/
theorem onRun_star {ν β 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] (B : HilbertBasis (ν → β) ℂ 𝒟) (A : Set ν)
    (o : lp (fun _ : A → β ↦ ℂ) 2 →L[ℂ] lp (fun _ : A → β ↦ ℂ) 2) :
    onRun B A (star o) = star (onRun B A o) := by
  obtain ⟨U, -, hO⟩ := exists_unitary_onRun B A
  refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℂ fun y ↦ ?_
  have h := HilbertTensor.star_map o
    (1 : lp (fun _ : {j // j ∉ A} → β ↦ ℂ) 2 →L[ℂ] lp (fun _ : {j // j ∉ A} → β ↦ ℂ) 2)
  rw [star_one] at h
  rw [star_eq_adjoint (onRun B A o), adjoint_inner_right, ← U.inner_map_map, hO, ← h,
    star_eq_adjoint, adjoint_inner_right, ← hO, U.inner_map_map]

/-- The norm of a run operator is at most that of the operator on the words on `A`. -/
theorem norm_onRun_le {ν β 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] (B : HilbertBasis (ν → β) ℂ 𝒟) (A : Set ν)
    (o : lp (fun _ : A → β ↦ ℂ) 2 →L[ℂ] lp (fun _ : A → β ↦ ℂ) 2) : ‖onRun B A o‖ ≤ ‖o‖ := by
  obtain ⟨U, -, hO⟩ := exists_unitary_onRun B A
  refine opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  rw [← U.norm_map, hO, ← U.norm_map z]
  refine (HilbertTensor.map o 1).le_of_opNorm_le ((HilbertTensor.norm_map_le _ _).trans ?_) _
  exact mul_le_of_le_one_right (norm_nonneg _) norm_id_le

/-- The run operator of a unitary is unitary. -/
theorem onRun_mem_unitary {ν β 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] (B : HilbertBasis (ν → β) ℂ 𝒟) (A : Set ν)
    {o : lp (fun _ : A → β ↦ ℂ) 2 →L[ℂ] lp (fun _ : A → β ↦ ℂ) 2} (ho : o ∈ unitary _) :
    onRun B A o ∈ unitary (𝒟 →L[ℂ] 𝒟) := by
  have hmul (p q : lp (fun _ : A → β ↦ ℂ) 2 →L[ℂ] lp (fun _ : A → β ↦ ℂ) 2) :
      onRun B A p * onRun B A q = onRun B A (p * q) := by
    refine B.ext_clm fun w ↦ ?_
    obtain ⟨f, hf, h⟩ := exists_isometry_onRun_ell2Basis B A w
    rw [← hf w fun _ _ ↦ rfl, mul_apply_eq_comp, h, h, h, mul_apply_eq_comp]
  rw [Unitary.mem_iff, ← onRun_star, hmul, hmul, Unitary.star_mul_self_of_mem ho,
    Unitary.mul_star_self_of_mem ho, onRun_one]
  exact ⟨rfl, rfl⟩

end CftAnyons
