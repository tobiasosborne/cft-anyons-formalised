/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StaticChain
public import CftAnyons.ForMathlib.DirichletPath
public import CftAnyons.ForMathlib.SiteOperator

/-!
# Self-adjointness and bounds of the terms of the chain

The hopping of the excitations is self-adjoint, and its form is at least `(m + 2)⁻²` times the
number of excitations. The coupling to the spins and its squares are self-adjoint and bounded by the
norms of the coupled matrices.
-/

public section

open ContinuousLinearMap Matrix
open scoped InnerProductSpace

namespace CftAnyons

section Abstract

variable {K S E : Type*} [Fintype K] [Fintype S] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {m : ℕ} {A A' : K → ℕ → S → E →L[ℂ] E} {p q : K → S → E →L[ℂ] E}

/-- The hopping is self-adjoint. Auxiliary to `module: static-chain.main`. -/
theorem isSelfAdjoint_hopping (hA : ∀ k i α, star (A k i α) = A' k i α) :
    IsSelfAdjoint (∑ k, ∑ α, (∑ i ∈ Finset.range (m + 1), 2 • (A' k i α * A k i α) -
      ∑ i ∈ Finset.range m, (A' k i α * A k (i + 1) α + A' k (i + 1) α * A k i α))) := by
  have hA' (k i α) : star (A' k i α) = A k i α := by rw [← hA, star_star]
  simp only [IsSelfAdjoint, star_sum, star_sub, star_add, star_mul, star_nsmul, hA, hA']
  simp only [add_comm]

/-- The form of the hopping bounds the number of excitations.
Auxiliary to `module: static-chain.main`. -/
theorem le_re_inner_hopping (hA : ∀ k i α, star (A k i α) = A' k i α) (y : E) :
    ((m : ℝ) + 2)⁻¹ ^ 2 * ∑ k, ∑ α, ∑ i ∈ Finset.range (m + 1), ‖A k i α y‖ ^ 2 ≤
      (⟪y, (∑ k, ∑ α, (∑ i ∈ Finset.range (m + 1), 2 • (A' k i α * A k i α) -
        ∑ i ∈ Finset.range m, (A' k i α * A k (i + 1) α + A' k (i + 1) α * A k i α))) y⟫_ℂ).re := by
  have h (k i j α) : ⟪y, (A' k i α * A k j α) y⟫_ℂ = ⟪A k i α y, A k j α y⟫_ℂ := by
    rw [← hA, star_eq_adjoint, mul_apply_eq_comp, adjoint_inner_right]
  simp only [sum_apply, sub_apply, inner_sum, inner_sub_right, Complex.re_sum, Complex.sub_re,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun α _ ↦ ?_
  have h1 := sum_norm_sq_le_dirichlet_form (𝕜 := ℂ) (fun i ↦ A k i α y) m
  rw [Finset.mul_sum] at h1
  refine h1.trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [two_smul, add_apply, inner_add_right, h, Complex.add_re, ← two_mul]
    exact congrArg (2 * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_apply, inner_add_right, h, h, Complex.add_re, two_mul]
    exact congrArg (_ + ·) (inner_re_symm (𝕜 := ℂ) _ _)

/-- The coupling is self-adjoint. Auxiliary to `module: static-chain.main`. -/
theorem isSelfAdjoint_coupling (hA : ∀ k i α, star (A k i α) = A' k i α)
    (hp : ∀ k α, IsSelfAdjoint (p k α)) (hq : ∀ k α, IsSelfAdjoint (q k α))
    (hpA : ∀ k α, Commute (p k α) (A k 0 α)) (hqA : ∀ k α, Commute (q k α) (A k m α)) (c : ℝ) :
    IsSelfAdjoint ((c : ℂ) • ∑ k, ∑ α, (p k α * (A k 0 α + A' k 0 α) -
      (A k m α + A' k m α) * q k α)) := by
  have hx (k i α) : IsSelfAdjoint (A k i α + A' k i α) := by
    rw [← hA]; exact IsSelfAdjoint.add_star_self _
  have hpx (k α) : Commute (p k α) (A k 0 α + A' k 0 α) := by
    refine (hpA k α).add_right ?_
    have h := (hpA k α).star_star
    rwa [hA, (hp k α).star_eq] at h
  have hqx (k α) : Commute (A k m α + A' k m α) (q k α) := by
    refine ((hqA k α).add_right ?_).symm
    have h := (hqA k α).star_star
    rwa [hA, (hq k α).star_eq] at h
  refine IsSelfAdjoint.smul (Complex.conj_ofReal c) (isSelfAdjoint_sum _ fun k _ ↦
    isSelfAdjoint_sum _ fun α _ ↦ IsSelfAdjoint.sub ?_ ?_)
  · exact ((hp k α).commute_iff (hx k 0 α)).1 (hpx k α)
  · exact ((hx k m α).commute_iff (hq k α)).1 (hqx k α)

/-- The squares of the coupled matrices are self-adjoint.
Auxiliary to `module: static-chain.main`. -/
theorem isSelfAdjoint_squares (hp : ∀ k α, IsSelfAdjoint (p k α))
    (hq : ∀ k α, IsSelfAdjoint (q k α)) (c : ℝ) :
    IsSelfAdjoint ((c : ℂ) • ∑ k, ∑ α, (p k α * p k α + q k α * q k α)) :=
  IsSelfAdjoint.smul (Complex.conj_ofReal c) (isSelfAdjoint_sum _ fun k _ ↦
    isSelfAdjoint_sum _ fun α _ ↦ by
      simp only [IsSelfAdjoint, star_add, star_mul, (hp k α).star_eq, (hq k α).star_eq])

variable {a b : S → ℝ}

omit [CompleteSpace E] in
private theorem norm_sum_sum_le {t : K → S → E →L[ℂ] E} {c : S → ℝ} (h : ∀ k α, ‖t k α‖ ≤ c α) :
    ‖∑ k, ∑ α, t k α‖ ≤ Fintype.card K * ∑ α, c α := by
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (∑ α, c α) fun k _ ↦ ?_).trans_eq ?_)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ h k α)
  · rw [nsmul_eq_mul, Finset.card_univ]

/-- The norm of the coupling. Auxiliary to `module: static-chain.main`. -/
theorem norm_coupling_le (hx : ∀ k i α, ‖A k i α + A' k i α‖ ≤ 1) (hp : ∀ k α, ‖p k α‖ ≤ a α)
    (hq : ∀ k α, ‖q k α‖ ≤ b α) :
    ‖∑ k, ∑ α, (p k α * (A k 0 α + A' k 0 α) - (A k m α + A' k m α) * q k α)‖ ≤
      Fintype.card K * ∑ α, (a α + b α) := by
  refine norm_sum_sum_le fun k α ↦ (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hx k 0 α)).trans
      (hp k α))
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hx k m α)).trans
      (hq k α))

/-- The norm of the squares. Auxiliary to `module: static-chain.main`. -/
theorem norm_squares_le (hp : ∀ k α, ‖p k α‖ ≤ a α) (hq : ∀ k α, ‖q k α‖ ≤ b α) :
    ‖∑ k, ∑ α, (p k α * p k α + q k α * q k α)‖ ≤
      Fintype.card K * ∑ α, (a α ^ 2 + b α ^ 2) := by
  refine norm_sum_sum_le fun k α ↦ (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [sq]
    exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) (hp k α))
  · rw [sq]
    exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) (hq k α))

/-- The norm of a sum of products. Auxiliary to `module: static-chain.main`. -/
theorem norm_products_le (hp : ∀ k α, ‖p k α‖ ≤ a α) (hq : ∀ k α, ‖q k α‖ ≤ b α) :
    ‖∑ k, ∑ α, p k α * q k α‖ ≤ Fintype.card K * ∑ α, (a α ^ 2 + b α ^ 2) := by
  refine norm_sum_sum_le fun k α ↦ (norm_mul_le _ _).trans ?_
  nlinarith [hp k α, hq k α, norm_nonneg (p k α), norm_nonneg (q k α), sq_nonneg (a α - b α),
    mul_le_mul (hp k α) (hq k α) (norm_nonneg _) ((norm_nonneg _).trans (hp k α)),
    sq_nonneg (a α), sq_nonneg (b α)]

end Abstract

section Letters

variable {I X S : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype S]
  [DecidableEq S]

/-- The placement of a matrix on the spins has at most the norm of the matrix.
Auxiliary to `module: static-chain.main`. -/
theorem norm_siteOp_spin_le (i : I) (M : Matrix X X ℂ) :
    ‖siteOp i (fromBlocks M 0 0 0 : Matrix (ChainLetter X S) (ChainLetter X S) ℂ)‖ ≤
      ‖toEuclideanCLM (𝕜 := ℂ) M‖ := by
  let φ : (EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X) →⋆ₙₐ[ℂ]
      (EuclideanSpace ℂ (I → ChainLetter X S) →L[ℂ] EuclideanSpace ℂ (I → ChainLetter X S)) :=
    { toFun := fun T ↦ siteOp i (fromBlocks ((toEuclideanCLM (𝕜 := ℂ)).symm T) 0 0 0)
      map_smul' := fun c T ↦ by
        rw [map_smul, MonoidHom.id_apply, ← map_smul (siteOp i), fromBlocks_smul]; simp
      map_zero' := by rw [map_zero, fromBlocks_zero, map_zero]
      map_add' := fun T T' ↦ by rw [map_add, ← map_add (siteOp i), fromBlocks_add]; simp
      map_mul' := fun T T' ↦ by rw [map_mul, ← map_mul (siteOp i), fromBlocks_multiply]; simp
      map_star' := fun T ↦ by
        rw [map_star, ← map_star (siteOp i), star_eq_conjTranspose, star_eq_conjTranspose,
          fromBlocks_conjTranspose]
        simp }
  have h := NonUnitalStarAlgHom.norm_apply_le φ (toEuclideanCLM (𝕜 := ℂ) M)
  have h1 : φ (toEuclideanCLM (𝕜 := ℂ) M) = siteOp i (fromBlocks M 0 0 0) := by
    change siteOp i (fromBlocks
      ((toEuclideanCLM (𝕜 := ℂ)).symm (toEuclideanCLM (𝕜 := ℂ) M)) 0 0 0) = _
    rw [StarAlgEquiv.symm_apply_apply]
  rwa [h1] at h

/-- The exchange of two letters has norm at most one. Auxiliary to `module: static-chain.main`. -/
theorem norm_siteOp_exchange_le {Z : Type*} [Fintype Z] [DecidableEq Z] (i : I) {a b : Z}
    (hab : a ≠ b) : ‖siteOp i (single a b 1) + siteOp i (single b a 1)‖ ≤ 1 := by
  set x := siteOp i (single a b (1 : ℂ)) + siteOp i (single b a 1) with hx
  have hs : star x = x := by
    rw [hx, star_add, ← map_star, ← map_star, star_eq_conjTranspose, star_eq_conjTranspose,
      conjTranspose_single, conjTranspose_single, star_one, add_comm]
  have h2 : x * x = siteOp i (single a a 1) + siteOp i (single b b 1) := by
    rw [hx, mul_add, add_mul, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      single_mul_single_same, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hab.symm,
      single_mul_single_of_ne _ _ _ _ hab, map_zero, mul_one, zero_add, add_zero, add_comm]
  have h4 : x * x * (x * x) = x * x := by
    rw [h2, mul_add, add_mul, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      single_mul_single_same, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hab.symm,
      single_mul_single_of_ne _ _ _ _ hab, map_zero, mul_one, zero_add, add_zero]
  have h5 : ‖x * x‖ = ‖x‖ * ‖x‖ := by
    have h := CStarRing.norm_star_mul_self (x := x); rwa [hs] at h
  have h6 : ‖x * x * (x * x)‖ = ‖x * x‖ * ‖x * x‖ := by
    have h := CStarRing.norm_star_mul_self (x := x * x)
    rwa [star_mul, hs] at h
  rw [h4, h5] at h6
  by_contra hlt
  have h7 : 1 < ‖x‖ := not_le.1 hlt
  have h8 : 1 < ‖x‖ * ‖x‖ := one_lt_mul_of_lt_of_le h7 h7.le
  nlinarith

end Letters

end CftAnyons
