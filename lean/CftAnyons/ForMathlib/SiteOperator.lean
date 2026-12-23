/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Operators on one letter of a word

For a matrix `a` on the letters `Z` and a position `i`, `Matrix.siteOp i a` acts by `a` on the
letter `i` of the words `I → Z` and leaves the other letters unchanged. This is a unital star
homomorphism from matrices to operators on `ℓ²(I → Z)`, and operators at different positions
commute.
-/

public section

namespace Matrix

variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

/-- The matrix on words that acts by `a` on the letter `i`. 
Auxiliary to `module: static-chain.main`. -/
@[expose] def siteMatrix (i : I) (a : Matrix Z Z ℂ) : Matrix (I → Z) (I → Z) ℂ :=
  fun y x ↦ if ∀ l, l ≠ i → y l = x l then a (y i) (x i) else 0

omit [Fintype I] [Fintype Z] [DecidableEq Z] in
private theorem agree_iff {i : I} {y z : I → Z} :
    (∀ l, l ≠ i → y l = z l) ↔ z = Function.update y i (z i) := by
  refine ⟨fun h ↦ funext fun l ↦ ?_, fun h l hl ↦ by rw [h, Function.update_of_ne hl]⟩
  by_cases hl : l = i
  · subst hl; simp
  · rw [Function.update_of_ne hl, h l hl]

/-- The product of two matrices at different positions acts on two letters.
Auxiliary to `module: static-chain.main`. -/
theorem siteMatrix_mul_siteMatrix_apply {i j : I} (hij : i ≠ j) (a b : Matrix Z Z ℂ) (y x : I → Z) :
    (siteMatrix i a * siteMatrix j b) y x =
      if ∀ l, l ≠ i → l ≠ j → y l = x l then a (y i) (x i) * b (y j) (x j) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update y i (x i))]
  · have h1 : ∀ l, l ≠ i → y l = Function.update y i (x i) l := fun l hl ↦ by simp [hl]
    have h2 : (∀ l, l ≠ j → Function.update y i (x i) l = x l) ↔
        ∀ l, l ≠ i → l ≠ j → y l = x l := by
      refine forall_congr' fun l ↦ ?_
      by_cases hl : l = i
      · subst hl; simp
      · simp [hl]
    simp only [siteMatrix, ite_eq_left h1, h2, Function.update_self, Function.update_of_ne hij.symm,
      mul_ite, mul_zero]
  · intro z _ hz
    by_cases h : ∀ l, l ≠ i → y l = z l
    · by_cases h' : ∀ l, l ≠ j → z l = x l
      · exact absurd (by rw [← h' i hij]; exact agree_iff.1 h) hz
      · simp [siteMatrix, ite_eq_right h']
    · simp [siteMatrix, ite_eq_right h]
  · simp

omit [Fintype Z] in
/-- The matrix of a diagonal matrix is diagonal. Auxiliary to `module: static-chain.main`. -/
theorem siteMatrix_diagonal (i : I) (d : Z → ℂ) :
    siteMatrix i (diagonal d) = diagonal fun x : I → Z ↦ d (x i) := by
  ext y x
  simp only [siteMatrix, diagonal_apply]
  by_cases h : y = x
  · simp [h]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd (funext fun l ↦ (eq_or_ne l i).elim (fun hl ↦ by rw [hl, h2]) (h1 l)) h
    · rfl
    · rfl

/-- `siteMatrix` is multiplicative. Auxiliary to `module: static-chain.main`. -/
theorem siteMatrix_mul (i : I) (a b : Matrix Z Z ℂ) :
    siteMatrix i (a * b) = siteMatrix i a * siteMatrix i b := by
  ext y x
  rw [Matrix.mul_apply]
  by_cases h : ∀ l, l ≠ i → y l = x l
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p ↦
      Function.update y i p)), Finset.sum_image]
    · simp only [siteMatrix, ite_eq_left h, Matrix.mul_apply, Function.update_self]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ite_eq_left fun l hl ↦ by simp [hl], ite_eq_left fun l hl ↦ by simp [hl, h l hl]]
    · exact fun p _ q _ h ↦ Function.update_injective _ _ h
    · intro z _ hz
      rw [siteMatrix, ite_eq_right, zero_mul]
      exact fun h' ↦ hz (Finset.mem_image.2 ⟨z i, Finset.mem_univ _, (agree_iff.1 h').symm⟩)
  · rw [siteMatrix, ite_eq_right h]
    refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
    by_cases h1 : ∀ l, l ≠ i → y l = z l
    · have h2 : ¬∀ l, l ≠ i → z l = x l := fun h2 ↦ h fun l hl ↦ (h1 l hl).trans (h2 l hl)
      simp only [siteMatrix, ite_eq_right h2, mul_zero]
    · simp only [siteMatrix, ite_eq_right h1, zero_mul]

/-- The operator on words that acts by the matrix `a` on the letter `i`, as a star homomorphism.
Auxiliary to `module: static-chain.main`. -/
noncomputable def siteOp (i : I) :
    Matrix Z Z ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ (I → Z) →L[ℂ] EuclideanSpace ℂ (I → Z)) :=
  (toEuclideanCLM (n := I → Z) (𝕜 := ℂ)).toStarAlgHom.comp
  { toFun := siteMatrix i
    map_one' := by rw [← diagonal_one, siteMatrix_diagonal, diagonal_one]
    map_mul' := siteMatrix_mul i
    map_zero' := by ext y x; simp [siteMatrix]
    map_add' := fun a b ↦ by
      ext y x; simp only [siteMatrix, Matrix.add_apply]; split_ifs <;> simp
    commutes' := fun c ↦ by
      rw [algebraMap_eq_diagonal, algebraMap_eq_diagonal, siteMatrix_diagonal]; rfl
    map_star' := fun a ↦ by
      ext y x
      simp only [siteMatrix, Matrix.star_apply]
      simp only [eq_comm (a := x _), apply_ite star, star_zero] }

/-- `siteOp` is the operator of `siteMatrix`. Auxiliary to `module: static-chain.main`. -/
theorem siteOp_apply (i : I) (a : Matrix Z Z ℂ) :
    siteOp i a = toEuclideanCLM (𝕜 := ℂ) (siteMatrix i a) := by rfl

/-- The product of two operators at different positions as a matrix.
Auxiliary to `module: static-chain.main`. -/
theorem siteOp_mul_siteOp {i j : I} (hij : i ≠ j) (a b : Matrix Z Z ℂ) :
    siteOp i a * siteOp j b = toEuclideanCLM (𝕜 := ℂ) (of fun y x : I → Z ↦
      if ∀ l, l ≠ i → l ≠ j → y l = x l then a (y i) (x i) * b (y j) (x j) else 0) := by
  rw [siteOp_apply, siteOp_apply, ← map_mul]
  congr 1
  ext y x
  exact siteMatrix_mul_siteMatrix_apply hij a b y x

/-- Operators at different positions commute. Auxiliary to `module: static-chain.main`. -/
theorem commute_siteOp {i j : I} (hij : i ≠ j) (a b : Matrix Z Z ℂ) :
    Commute (siteOp i a) (siteOp j b) := by
  rw [Commute, SemiconjBy, siteOp_mul_siteOp hij, siteOp_mul_siteOp hij.symm]
  congr 1
  ext y x
  have h : (∀ l, l ≠ i → l ≠ j → y l = x l) ↔ ∀ l, l ≠ j → l ≠ i → y l = x l :=
    forall_congr' fun l ↦ ⟨fun h h1 h2 ↦ h h2 h1, fun h h1 h2 ↦ h h2 h1⟩
  simp only [of_apply, h, mul_comm]

/-- The action on a basis vector. Auxiliary to `module: static-chain.main`. -/
theorem siteOp_single (i : I) (a : Matrix Z Z ℂ) (x : I → Z) :
    siteOp i a (EuclideanSpace.single x 1) =
      ∑ p, a p (x i) • EuclideanSpace.single (Function.update x i p) (1 : ℂ) := by
  ext y
  rw [siteOp_apply, ofLp_toEuclideanCLM]
  simp only [PiLp.ofLp_single, mulVec_single_one, col_apply, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases h : ∀ l, l ≠ i → x l = y l
  · rw [Finset.sum_eq_single (y i)]
    · rw [ite_eq_left (agree_iff.1 h), siteMatrix, ite_eq_left fun l hl ↦ (h l hl).symm]
    · exact fun p _ hp ↦ ite_eq_right fun h' ↦ hp (by rw [h']; simp)
    · simp
  · rw [siteMatrix, ite_eq_right fun h' ↦ h fun l hl ↦ (h' l hl).symm]
    exact (Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun h' ↦ h fun l hl ↦ by
      rw [h']; simp [hl]).symm

/-- The action of a diagonal matrix in coordinates. Auxiliary to `module: static-chain.main`. -/
theorem siteOp_diagonal (i : I) (d : Z → ℂ) (y : EuclideanSpace ℂ (I → Z)) (x : I → Z) :
    siteOp i (diagonal d) y x = d (x i) * y x := by
  rw [siteOp_apply, ofLp_toEuclideanCLM, siteMatrix_diagonal, mulVec_diagonal]

/-- The norm is bounded independently of the length of the word.
Auxiliary to `module: static-chain.main`. -/
theorem norm_siteOp_le (i : I) (a : Matrix Z Z ℂ) :
    ‖siteOp i a‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) a‖ := by
  let φ : (EuclideanSpace ℂ Z →L[ℂ] EuclideanSpace ℂ Z) →⋆ₐ[ℂ]
      (EuclideanSpace ℂ (I → Z) →L[ℂ] EuclideanSpace ℂ (I → Z)) :=
    (siteOp i).comp (toEuclideanCLM (n := Z) (𝕜 := ℂ)).symm.toStarAlgHom
  have h := NonUnitalStarAlgHom.norm_apply_le φ (toEuclideanCLM (𝕜 := ℂ) a)
  simpa [φ] using h

end Matrix
