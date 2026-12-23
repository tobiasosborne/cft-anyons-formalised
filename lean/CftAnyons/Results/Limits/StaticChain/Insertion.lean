/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StaticChain
public import CftAnyons.ForMathlib.SiteOperator
import CftAnyons.Results.Limits.StaticChain.Sites

/-!
# The insertion of empty registers

The insertion of empty registers between the spins is an isometry. It intertwines the operators on
the spins, and an excitation can be annihilated only where it was created. A vector that is
orthogonal to its range has an excitation at a register or a letter that is not allowed.
-/

public section

open Matrix ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

/-- The word with the spins `x` and empty registers. -/
private def spinWord (n R : ℕ) {X : Type*} (S : Type*) (x : ZMod n → X) (j : ZMod (n * R)) :
    ChainLetter X S :=
  if j.val % R = 0 then .inl (x ((j.val / R : ℕ) : ZMod n)) else .inr none

/-- The cost of a word: the number of letters that are not allowed. -/
private def cost (n R : ℕ) [NeZero (n * R)] {X S : Type*} (w : ZMod (n * R) → ChainLetter X S) :
    ℕ :=
  (Finset.univ.filter fun j : ZMod (n * R) ↦ ¬(w j).allowed (j.val % R)).card

section Words

variable {n R : ℕ} [NeZero n] {X S : Type*}

private theorem mod_groupSite (k : ZMod n) {i : ℕ} (hi : i < R) :
    ((k.val * R + i : ℕ) : ZMod (n * R)).val % R = i := by
  rw [val_groupSite k hi, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private theorem spinWord_zero (hR : 0 < R) (x : ZMod n → X) (k : ZMod n) :
    spinWord n R S x ((k.val * R + 0 : ℕ) : ZMod (n * R)) = .inl (x k) := by
  rw [spinWord, mod_groupSite k hR, ite_eq_left rfl, val_groupSite k hR, add_zero,
    Nat.mul_div_cancel _ hR, ZMod.natCast_zmod_val]

private theorem spinWord_succ (x : ZMod n → X) (k : ZMod n) {i : ℕ} (hi : i + 1 < R) :
    spinWord n R S x ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) = .inr none := by
  rw [spinWord, mod_groupSite k hi, ite_eq_right (Nat.succ_ne_zero i)]

private theorem spinWord_injective (hR : 0 < R) :
    Function.Injective (spinWord n R S : (ZMod n → X) → _) := fun x y h ↦ funext fun k ↦ by
  have h1 := congrFun h ((k.val * R + 0 : ℕ) : ZMod (n * R))
  rwa [spinWord_zero hR, spinWord_zero hR, Sum.inl.injEq] at h1

private theorem cost_eq_zero [NeZero (n * R)] {w : ZMod (n * R) → ChainLetter X S}
    (h0 : ∀ k : ZMod n, ∃ x, w ((k.val * R + 0 : ℕ) : ZMod (n * R)) = .inl x)
    (h1 : ∀ (k : ZMod n) i, i + 1 < R →
      ∃ a, w ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) = .inr a) : cost n R w = 0 := by
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ ↦ not_not.2 ?_)
  obtain ⟨k, i, hi, rfl⟩ := exists_groupSite j
  rw [mod_groupSite k hi]
  rcases i with _ | i
  · obtain ⟨x, hx⟩ := h0 k; rw [hx]; simp [ChainLetter.allowed]
  · obtain ⟨x, hx⟩ := h1 k i hi; rw [hx]; simp [ChainLetter.allowed]

/-- A word with allowed letters and without excitations is a word of spins. -/
private theorem exists_eq_spinWord [NeZero (n * R)] {w : ZMod (n * R) → ChainLetter X S}
    (h0 : cost n R w = 0) (h1 : ∀ (k : ZMod n) i, i + 1 < R → ∀ α,
      w ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) ≠ .inr (some α)) :
    ∃ x, w = spinWord n R S x := by
  have h2 (k : ZMod n) {i : ℕ} (hi : i < R) :
      (w ((k.val * R + i : ℕ) : ZMod (n * R))).allowed i := by
    have h := not_not.1 (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0)
      (Finset.mem_univ ((k.val * R + i : ℕ) : ZMod (n * R))))
    rwa [mod_groupSite k hi] at h
  have hR : 0 < R := Nat.pos_of_ne_zero fun h ↦ NeZero.ne (n * R) (by simp [h])
  have h3 (k : ZMod n) : ∃ x, w ((k.val * R + 0 : ℕ) : ZMod (n * R)) = .inl x := by
    have h := h2 k hR
    rcases hw : w ((k.val * R + 0 : ℕ) : ZMod (n * R)) with x | a
    · exact ⟨x, rfl⟩
    · rw [hw] at h; simp [ChainLetter.allowed] at h
  choose x hx using h3
  refine ⟨x, funext fun j ↦ ?_⟩
  obtain ⟨k, i, hi, rfl⟩ := exists_groupSite j
  rcases i with _ | i
  · rw [hx, spinWord_zero hR]
  · rw [spinWord_succ x k hi]
    have h := h2 k hi
    rcases hw : w ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) with y | _ | α
    · rw [hw] at h; simp [ChainLetter.allowed] at h
    · rfl
    · exact absurd hw (h1 k i hi α)

end Words

variable {n R : ℕ} [NeZero n] [NeZero (n * R)] {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S]
  [DecidableEq S]

private theorem chainInsert_single (x : ZMod n → X) :
    chainInsert n R X S (EuclideanSpace.single x 1) =
      EuclideanSpace.single (spinWord n R S x) 1 := by
  have h := (EuclideanSpace.basisFun (ZMod n → X) ℂ).toBasis.constr_basis ℂ
    (fun x ↦ (EuclideanSpace.single (spinWord n R S x) 1 : ChainWords (n * R) X S)) x
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
  exact h

section Ext

variable {ι E F G : Type*} [Finite ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

private theorem clm_ext {f g : EuclideanSpace ℂ ι →L[ℂ] E}
    (h : ∀ x, f (EuclideanSpace.single x 1) = g (EuclideanSpace.single x 1)) : f = g := by
  have := Fintype.ofFinite ι
  exact ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun ι ℂ).toBasis.ext fun x ↦ by
    simpa using h x)

private theorem apply_apply_ext (J : EuclideanSpace ℂ ι →L[ℂ] E) (f : E →L[ℂ] F)
    (g : EuclideanSpace ℂ ι →L[ℂ] F)
    (h : ∀ x, f (J (EuclideanSpace.single x 1)) = g (EuclideanSpace.single x 1)) (ψ) :
    f (J ψ) = g ψ :=
  DFunLike.congr_fun (clm_ext (f := f ∘L J) (g := g) h) ψ

private theorem apply_apply_eq_zero (J : EuclideanSpace ℂ ι →L[ℂ] E) (f : E →L[ℂ] F)
    (h : ∀ x, f (J (EuclideanSpace.single x 1)) = 0) (ψ) : f (J ψ) = 0 :=
  apply_apply_ext J f 0 h ψ

private theorem apply_apply_apply_eq_zero (J : EuclideanSpace ℂ ι →L[ℂ] E) (f : E →L[ℂ] F)
    (g : F →L[ℂ] G) (h : ∀ x, g (f (J (EuclideanSpace.single x 1))) = 0) (ψ) : g (f (J ψ)) = 0 :=
  apply_apply_eq_zero J (g ∘L f) h ψ

end Ext

/-- The insertion of empty registers is an isometry. Auxiliary to `module: static-chain.main`. -/
theorem exists_chainInsert_eq (hR : 0 < R) :
    ∃ J : EuclideanSpace ℂ (ZMod n → X) →ₗᵢ[ℂ] ChainWords (n * R) X S,
      J.toContinuousLinearMap = chainInsert n R X S := by
  have h1 : (chainInsert n R X S).toLinearMap ∘
      (EuclideanSpace.basisFun (ZMod n → X) ℂ).toBasis =
      fun x ↦ EuclideanSpace.single (spinWord n R S x) 1 := by
    funext x
    simpa using chainInsert_single x
  refine ⟨LinearMap.isometryOfOrthonormal (chainInsert n R X S).toLinearMap
    (v := (EuclideanSpace.basisFun (ZMod n → X) ℂ).toBasis)
    (EuclideanSpace.basisFun (ZMod n → X) ℂ).orthonormal ?_, ?_⟩
  · rw [h1]
    exact EuclideanSpace.orthonormal_single.comp _ (spinWord_injective hR)
  · ext1 x; rfl

/-- An operator on a spin commutes with the insertion. Auxiliary to `module: static-chain.main`. -/
theorem siteOp_spin_chainInsert (hR : 0 < R) (k : ZMod n) (M : Matrix X X ℂ)
    (ψ : EuclideanSpace ℂ (ZMod n → X)) :
    siteOp ((k.val * R + 0 : ℕ) : ZMod (n * R))
      (fromBlocks M 0 0 0 : Matrix (ChainLetter X S) (ChainLetter X S) ℂ) (chainInsert n R X S ψ) =
      chainInsert n R X S (siteOp k M ψ) := by
  have h (x : ZMod n → X) (y : X) : Function.update (spinWord n R S x)
      ((k.val * R + 0 : ℕ) : ZMod (n * R)) (.inl y) = spinWord n R S (Function.update x k y) := by
    funext j
    obtain ⟨l, i, hi, rfl⟩ := exists_groupSite j
    rcases i with _ | i
    · rcases eq_or_ne l k with rfl | hl
      · simp only [spinWord_zero hR, Function.update_self]
      · rw [Function.update_of_ne fun h ↦ hl (groupSite_injective hR hR h).1, spinWord_zero hR,
          spinWord_zero hR, Function.update_of_ne hl]
    · rw [Function.update_of_ne fun h ↦ (Nat.succ_ne_zero i) (groupSite_injective hi hR h).2,
        spinWord_succ _ _ hi, spinWord_succ _ _ hi]
  refine apply_apply_ext (chainInsert n R X S) _ (chainInsert n R X S ∘L siteOp k M) (fun x ↦ ?_) ψ
  rw [ContinuousLinearMap.comp_apply, chainInsert_single, siteOp_single, siteOp_single,
    spinWord_zero hR, map_sum, Fintype.sum_sum_type]
  simp only [map_smul, chainInsert_single, h, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
    Matrix.zero_apply, zero_smul, Finset.sum_const_zero]
  exact add_zero _

/-- There are no excitations to annihilate after the insertion.
Auxiliary to `module: static-chain.main`. -/
theorem siteOp_annihilate_chainInsert (k : ZMod n) {i : ℕ} (hi : i + 1 < R) (α : S)
    (ψ : EuclideanSpace ℂ (ZMod n → X)) :
    siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) (single (.inr none) (.inr (some α)) 1 :
      Matrix (ChainLetter X S) (ChainLetter X S) ℂ) (chainInsert n R X S ψ) = 0 := by
  refine apply_apply_eq_zero (chainInsert n R X S) _ (fun x ↦ ?_) ψ
  rw [chainInsert_single, siteOp_single, spinWord_succ _ _ hi]
  simp

/-- An excitation is annihilated only where it was created.
Auxiliary to `module: static-chain.main`. -/
theorem siteOp_annihilate_create_chainInsert (k l : ZMod n) {i j : ℕ} (hi : i + 1 < R)
    (hj : j + 1 < R) (α β : S) (ψ : EuclideanSpace ℂ (ZMod n → X)) :
    siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) (single (.inr none) (.inr (some α)) 1 :
        Matrix (ChainLetter X S) (ChainLetter X S) ℂ)
      (siteOp ((l.val * R + (j + 1) : ℕ) : ZMod (n * R)) (single (.inr (some β)) (.inr none) 1)
        (chainInsert n R X S ψ)) =
      if k = l ∧ i = j ∧ α = β then chainInsert n R X S ψ else 0 := by
  by_cases h : k = l ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h
    rw [← mul_apply_eq_comp, ← map_mul]
    rcases eq_or_ne α β with rfl | hα
    · rw [single_mul_single_same, ite_eq_left ⟨rfl, rfl, rfl⟩]
      refine apply_apply_ext (chainInsert n R X S) _ (chainInsert n R X S) (fun x ↦ ?_) ψ
      rw [chainInsert_single, siteOp_single, spinWord_succ _ _ hi,
        Finset.sum_eq_single (.inr none)]
      · rw [single_apply_same, mul_one, one_smul]
        congr 1
        exact Function.update_eq_self_iff.2 (spinWord_succ x k hi).symm
      · intro p _ hp
        rw [single_apply_of_row_ne hp.symm, zero_smul]
      · simp
    · rw [single_mul_single_of_ne _ _ _ _ (by simpa using hα), map_zero,
        ite_eq_right fun h ↦ hα h.2.2]
      rfl
  · rw [ite_eq_right fun h' ↦ h ⟨h'.1, h'.2.1⟩, ← mul_apply_eq_comp, (commute_siteOp (fun h' ↦ h
      (by have := groupSite_injective hi hj h'; exact ⟨this.1, by omega⟩)) _ _).eq,
      mul_apply_eq_comp, siteOp_annihilate_chainInsert k hi, map_zero]

private theorem monomialOp_id_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ) :
    monomialOp id c = toEuclideanCLM (𝕜 := ℂ) (diagonal c) := by
  refine clm_ext fun x ↦ ?_
  have h1 := (EuclideanSpace.basisFun ι ℂ).toBasis.constr_basis ℂ
    (fun x ↦ c x • EuclideanSpace.single (id x) (1 : ℂ)) x
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h1
  refine Eq.trans h1 ?_
  ext v
  rw [ofLp_toEuclideanCLM, mulVec_diagonal]
  by_cases hv : v = x <;> simp [hv]

private theorem monomialOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ)
    (y : EuclideanSpace ℂ ι) (w : ι) : monomialOp id c y w = c w * y w := by
  rw [monomialOp_id_eq, ofLp_toEuclideanCLM, mulVec_diagonal]

omit [NeZero n] in
/-- The cost of the letters that are not allowed is self-adjoint.
Auxiliary to `module: static-chain.main`. -/
theorem isSelfAdjoint_cost : IsSelfAdjoint (monomialOp id
    (fun w : ZMod (n * R) → ChainLetter X S ↦ ((Finset.univ.filter
      fun j : ZMod (n * R) ↦ ¬(w j).allowed (j.val % R)).card : ℂ))) := by
  rw [IsSelfAdjoint, monomialOp_id_eq, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 2
  funext w
  simp

omit [NeZero n] in
private theorem monomialOp_cost_single {w : ZMod (n * R) → ChainLetter X S} (h : cost n R w = 0) :
    monomialOp id (fun w : ZMod (n * R) → ChainLetter X S ↦ ((Finset.univ.filter
      fun j : ZMod (n * R) ↦ ¬(w j).allowed (j.val % R)).card : ℂ)) (EuclideanSpace.single w 1) =
      0 := by
  ext v
  rw [monomialOp_apply]
  by_cases hv : v = w
  · rw [show (Finset.univ.filter fun j : ZMod (n * R) ↦ ¬(v j).allowed (j.val % R)).card = 0
      from hv ▸ h]
    simp
  · simp [hv]

/-- The inserted words have only allowed letters. Auxiliary to `module: static-chain.main`. -/
theorem cost_chainInsert (hR : 0 < R) (ψ : EuclideanSpace ℂ (ZMod n → X)) :
    monomialOp id (fun w : ZMod (n * R) → ChainLetter X S ↦ ((Finset.univ.filter
      fun j : ZMod (n * R) ↦ ¬(w j).allowed (j.val % R)).card : ℂ)) (chainInsert n R X S ψ) =
      0 := by
  refine apply_apply_eq_zero (chainInsert n R X S) _ (fun x ↦ ?_) ψ
  rw [chainInsert_single]
  exact monomialOp_cost_single (cost_eq_zero (fun k ↦ ⟨_, spinWord_zero hR x k⟩)
    fun k i hi ↦ ⟨_, spinWord_succ x k hi⟩)

/-- One excitation at a register is an allowed letter. Auxiliary to `module: static-chain.main`. -/
theorem cost_create_chainInsert (hR : 0 < R) (k : ZMod n) {i : ℕ} (hi : i + 1 < R) (α : S)
    (ψ : EuclideanSpace ℂ (ZMod n → X)) :
    monomialOp id (fun w : ZMod (n * R) → ChainLetter X S ↦ ((Finset.univ.filter
      fun j : ZMod (n * R) ↦ ¬(w j).allowed (j.val % R)).card : ℂ))
      (siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) (single (.inr (some α)) (.inr none) 1)
        (chainInsert n R X S ψ)) = 0 := by
  refine apply_apply_apply_eq_zero (chainInsert n R X S) _ _ (fun x ↦ ?_) ψ
  rw [chainInsert_single, siteOp_single, spinWord_succ _ _ hi,
    Finset.sum_eq_single (.inr (some α)), single_apply_same, one_smul]
  · refine monomialOp_cost_single (cost_eq_zero (fun l ↦ ⟨x l, ?_⟩) fun l j hj ↦ ?_)
    · rw [Function.update_of_ne fun h ↦ (Nat.succ_ne_zero i)
        (groupSite_injective hR hi h).2.symm, spinWord_zero hR]
    · by_cases h : ((l.val * R + (j + 1) : ℕ) : ZMod (n * R)) =
        ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
      · exact ⟨some α, by rw [h, Function.update_self]⟩
      · exact ⟨none, by rw [Function.update_of_ne h, spinWord_succ _ _ hj]⟩
  · intro p _ hp
    rw [single_apply_of_row_ne hp.symm, zero_smul]
  · simp

private theorem re_inner_diagonal {ι : Type*} [Fintype ι] {y z : EuclideanSpace ℂ ι} (d : ι → ℝ)
    (h : ∀ w, z w = d w * y w) : (⟪y, z⟫_ℂ).re = ∑ w, d w * ‖y w‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [h, RCLike.inner_apply, mul_assoc, Complex.re_ofReal_mul, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [NeZero n] in
/-- The cost of the letters that are not allowed is not negative.
Auxiliary to `module: static-chain.main`. -/
theorem re_inner_cost_nonneg (y : ChainWords (n * R) X S) :
    0 ≤ (⟪y, monomialOp id (fun w : ZMod (n * R) → ChainLetter X S ↦ ((Finset.univ.filter
      fun j : ZMod (n * R) ↦ ¬(w j).allowed (j.val % R)).card : ℂ)) y⟫_ℂ).re := by
  rw [re_inner_diagonal (fun w ↦ (cost n R w : ℝ)) fun w ↦ by
    rw [monomialOp_apply, Complex.ofReal_natCast]; rfl]
  positivity

private theorem norm_sq_annihilate {I : Type*} [Fintype I] [DecidableEq I] (i : I) (α : S)
    (y : EuclideanSpace ℂ (I → ChainLetter X S)) :
    ‖siteOp i (single (.inr none) (.inr (some α)) 1 :
      Matrix (ChainLetter X S) (ChainLetter X S) ℂ) y‖ ^ 2 =
      ∑ w, (if w i = .inr (some α) then 1 else 0) * ‖y w‖ ^ 2 := by
  have h1 : ‖siteOp i (single (.inr none) (.inr (some α)) 1 :
      Matrix (ChainLetter X S) (ChainLetter X S) ℂ) y‖ ^ 2 = (⟪y, siteOp i
        (diagonal (Pi.single (.inr (some α)) 1) : Matrix (ChainLetter X S) (ChainLetter X S) ℂ)
          y⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_right, ← star_eq_adjoint, ← map_star,
      star_eq_conjTranspose, conjTranspose_single, star_one, ← mul_apply_eq_comp, ← map_mul,
      single_mul_single_same, mul_one, diagonal_single]
    rfl
  rw [h1]
  refine re_inner_diagonal _ fun w ↦ ?_
  rw [siteOp_diagonal, Pi.single_apply]
  split_ifs <;> simp

/-- A vector that is orthogonal to the range of the insertion has an excitation at a register or a
letter that is not allowed. Auxiliary to `module: static-chain.main`. -/
theorem norm_sq_le_excitations_add_cost {m : ℕ} (hm : R = m + 2) {y : ChainWords (n * R) X S}
    (hy : ∀ ψ, ⟪chainInsert n R X S ψ, y⟫_ℂ = 0) :
    ‖y‖ ^ 2 ≤ ∑ k : ZMod n, ∑ α : S, ∑ i ∈ Finset.range (m + 1),
      ‖siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) (single (.inr none) (.inr (some α)) 1 :
        Matrix (ChainLetter X S) (ChainLetter X S) ℂ) y‖ ^ 2 +
      (⟪y, monomialOp id (fun w : ZMod (n * R) → ChainLetter X S ↦ ((Finset.univ.filter
        fun j : ZMod (n * R) ↦ ¬(w j).allowed (j.val % R)).card : ℂ)) y⟫_ℂ).re := by
  rw [re_inner_diagonal (fun w ↦ (cost n R w : ℝ)) fun w ↦ by
    rw [monomialOp_apply, Complex.ofReal_natCast]; rfl, EuclideanSpace.norm_sq_eq]
  simp only [norm_sq_annihilate, Finset.sum_comm (t := (Finset.univ : Finset (ZMod (n * R) → _))),
    ← Finset.sum_mul, ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases h0 : y w = 0
  · simp [h0]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  have h1 : 0 ≤ ∑ k : ZMod n, ∑ α : S, ∑ i ∈ Finset.range (m + 1),
      if w ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) = .inr (some α) then (1 : ℝ) else 0 := by
    positivity
  rcases Nat.eq_zero_or_pos (cost n R w) with hc | hc
  · by_contra h2
    have h3 (k : ZMod n) (i) (hi : i + 1 < R) (α) :
        w ((k.val * R + (i + 1) : ℕ) : ZMod (n * R)) ≠ .inr (some α) := by
      refine fun hw ↦ h2 ?_
      rw [hc, Nat.cast_zero, add_zero]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ k))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ α))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by positivity)
        (Finset.mem_range.2 (by omega : i < m + 1)))
      rw [ite_eq_left hw]
    obtain ⟨x, rfl⟩ := exists_eq_spinWord hc h3
    have h4 := hy (EuclideanSpace.single x 1)
    rw [chainInsert_single, EuclideanSpace.inner_single_left] at h4
    exact h0 (by simpa using h4)
  · have h2 : (1 : ℝ) ≤ cost n R w := by exact_mod_cast hc
    linarith

end CftAnyons
