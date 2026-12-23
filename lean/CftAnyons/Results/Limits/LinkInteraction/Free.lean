/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LinkInteraction
import CftAnyons.Results.Limits.LinkInteraction.Weyl

/-!
# The number of occupied links

The insertion of empty links is an isometry onto the kernel of the number of occupied links, which
is at least one on the complement. The interaction of spins and links is self-adjoint.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

noncomputable section

section Monomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates of a vector under a diagonal monomial operator. -/
theorem monomialOp_id_apply (c : ι → ℂ) (v : EuclideanSpace ℂ ι) (y : ι) :
    (monomialOp id c v) y = c y * v y := by
  let P : EuclideanSpace ℂ ι →L[ℂ] ℂ := EuclideanSpace.proj y
  have h : P ∘L monomialOp id c = c y • P := by
    refine clm_ext_single fun x ↦ ?_
    rw [comp_apply, monomialOp_single, smul_apply, map_smul]
    change c x * (EuclideanSpace.single x (1 : ℂ)) y = c y * (EuclideanSpace.single x (1 : ℂ)) y
    rw [PiLp.single_apply]
    split_ifs with hx
    · rw [hx]
    · rw [mul_zero, mul_zero]
  exact congrArg (fun T ↦ T v) h

/-- A diagonal monomial operator with real entries is self-adjoint. -/
theorem isSelfAdjoint_monomialOp_id {c : ι → ℂ} (hc : ∀ x, starRingEnd ℂ (c x) = c x) :
    IsSelfAdjoint (monomialOp id c) := by
  refine clm_ext_single fun x ↦ ?_
  ext y
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_apply_coord, monomialOp_single,
    monomialOp_single, inner_smul_left, hc, EuclideanSpace.inner_single_left, map_one, one_mul]
  simp only [id_eq, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with hx
  · rw [hx]
  · rw [mul_zero, mul_zero]

end Monomial

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {d : ℕ}

/-- The interaction of spins and links is self-adjoint. -/
theorem isSelfAdjoint_linkInteraction (s t : E → V)
    (K : EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d)) :
    IsSelfAdjoint (linkInteraction s t K) := by
  refine isSelfAdjoint_sum _ fun v _ ↦ isSelfAdjoint_sum _ fun h _ ↦ ?_
  rw [IsSelfAdjoint, star_add, star_smul, star_smul, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, adjoint_adjoint, add_comm]
  congr 2
  exact Complex.conj_conj _

variable [NeZero d]

variable (E) in
/-- The insertion of empty links on a basis vector. -/
theorem linkInsert_single (x : V → Fin d) :
    linkInsert V E d (EuclideanSpace.single x 1) = EuclideanSpace.single (x, 0) 1 := by
  have h := (EuclideanSpace.basisFun (V → Fin d) ℂ).toBasis.constr_basis ℂ
    (fun x ↦ EuclideanSpace.single (x, (0 : E → LinkLabel V d)) (1 : ℂ)) x
  rwa [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h

variable (V E d)

/-- The insertion of empty links is an isometry. -/
theorem exists_linkInsert_isometry : ∃ J : EuclideanSpace ℂ (V → Fin d) →ₗᵢ[ℂ] LinkSpace V E d,
    J.toContinuousLinearMap = linkInsert V E d := by
  have h : adjoint (linkInsert V E d) ∘L linkInsert V E d = 1 := by
    refine clm_ext_single fun x ↦ ?_
    ext y
    rw [comp_apply, adjoint_apply_coord, linkInsert_single, linkInsert_single,
      EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
    change _ = (EuclideanSpace.single x (1 : ℂ)) y
    rw [PiLp.single_apply]
    simp
  exact ⟨⟨(linkInsert V E d).toLinearMap,
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 h⟩, rfl⟩

/-- The number of occupied links is self-adjoint. -/
theorem isSelfAdjoint_linkCost : IsSelfAdjoint (linkCost V E d) :=
  isSelfAdjoint_monomialOp_id fun _ ↦ Complex.conj_natCast _

/-- Empty links cost nothing. -/
theorem linkCost_comp_linkInsert : linkCost V E d ∘L linkInsert V E d = 0 := by
  refine clm_ext_single fun x ↦ ?_
  rw [comp_apply, linkInsert_single, linkCost, monomialOp_single]
  simp

variable {V E d}

/-- The number of occupied links is at least one off the empty links. -/
theorem norm_sq_le_inner_linkCost {y : LinkSpace V E d}
    (hy : ∀ x, ⟪linkInsert V E d x, y⟫_ℂ = 0) :
    ‖y‖ ^ 2 ≤ (⟪y, linkCost V E d y⟫_ℂ).re := by
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [linkCost, monomialOp_id_apply]
  obtain ⟨x, ω⟩ := x
  by_cases hω : ω = 0
  · have h := hy (EuclideanSpace.single x 1)
    rw [linkInsert_single, EuclideanSpace.inner_single_left, map_one, one_mul] at h
    rw [hω, h]
    simp
  · have h1 : 1 ≤ (Finset.univ.filter fun e ↦ ω e ≠ 0).card := by
      obtain ⟨e, he⟩ := Function.ne_iff.1 hω
      exact Finset.card_pos.2 ⟨e, by simpa using he⟩
    have h2 : (⟪y (x, ω), ((Finset.univ.filter fun e ↦ ω e ≠ 0).card : ℂ) * y (x, ω)⟫_ℂ).re =
        (Finset.univ.filter fun e ↦ ω e ≠ 0).card * ‖y (x, ω)‖ ^ 2 := by
      rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_natCast,
        Complex.re_ofReal_mul]
      exact congrArg _ (by norm_cast)
    rw [h2]
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast h1)

end

end CftAnyons
