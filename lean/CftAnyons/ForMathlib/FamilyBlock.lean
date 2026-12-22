/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Subspace

/-! # Operators in blocks along a finite family of isometries with orthogonal ranges -/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

/-- The adjoint of an isometry is a left inverse. -/
theorem adjoint_apply_self {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (f : E →ₗᵢ[ℂ] F) (x : E) : adjoint f.toContinuousLinearMap (f x) = x := by
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right]
  exact f.inner_map_map y x

variable {κ : Type*} [Fintype κ] {L : κ → Type*} [∀ c, NormedAddCommGroup (L c)]
  [∀ c, InnerProductSpace ℂ (L c)] [∀ c, CompleteSpace (L c)]
  {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {V : ∀ c, L c →ₗᵢ[ℂ] R}

/-- `t c` on the range of `V c` for every `c`, and the scalar `z` on the rest. -/
def familyBlock (V : ∀ c, L c →ₗᵢ[ℂ] R) (t : ∀ c, L c →L[ℂ] L c) (z : ℂ) : R →L[ℂ] R :=
  z • 1 + ∑ c, (V c).toContinuousLinearMap ∘L (t c - z • 1) ∘L adjoint (V c).toContinuousLinearMap

/-- The block operator on a vector. -/
theorem familyBlock_apply (t : ∀ c, L c →L[ℂ] L c) (z : ℂ) (x : R) : familyBlock V t z x =
    z • x + ∑ c, V c (t c (adjoint (V c).toContinuousLinearMap x) -
      z • adjoint (V c).toContinuousLinearMap x) := by
  simp [familyBlock]

omit [Fintype κ] in
private theorem adjoint_apply_other (hV : OrthogonalFamily ℂ L V) {c d : κ} (h : c ≠ d) (ξ : L d) :
    adjoint (V c).toContinuousLinearMap (V d ξ) = 0 := by
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right, inner_zero_right]
  exact hV h y ξ

private theorem adjoint_sum (hV : OrthogonalFamily ℂ L V) (ξ : ∀ c, L c) (d : κ) :
    adjoint (V d).toContinuousLinearMap (∑ c, V c (ξ c)) = ξ d := by
  classical
  rw [map_sum, Finset.sum_eq_single d, adjoint_apply_self]
  · exact fun c _ h ↦ adjoint_apply_other hV h.symm _
  · simp

/-- The component of the image along one of the isometries. -/
theorem adjoint_familyBlock (hV : OrthogonalFamily ℂ L V) (t : ∀ c, L c →L[ℂ] L c) (z : ℂ) (x : R)
    (d : κ) : adjoint (V d).toContinuousLinearMap (familyBlock V t z x) =
      t d (adjoint (V d).toContinuousLinearMap x) := by
  rw [familyBlock_apply, map_add, map_smul, adjoint_sum hV]
  abel

/-- On the range of one of the isometries the block operator acts as the block. -/
theorem familyBlock_isometry (hV : OrthogonalFamily ℂ L V) (t : ∀ c, L c →L[ℂ] L c) (z : ℂ) (d : κ)
    (ξ : L d) : familyBlock V t z (V d ξ) = V d (t d ξ) := by
  classical
  rw [familyBlock_apply, Finset.sum_eq_single d, adjoint_apply_self, map_sub, map_smul]
  · abel
  · intro c _ h; simp [adjoint_apply_other hV h]
  · simp

/-- Unit blocks and the scalar one give the identity. -/
theorem familyBlock_one : familyBlock V (fun _ ↦ 1) 1 = 1 := by simp [familyBlock]

/-- Block operators of the same family multiply blockwise. -/
theorem familyBlock_mul (hV : OrthogonalFamily ℂ L V) (t s : ∀ c, L c →L[ℂ] L c) (z w : ℂ) :
    familyBlock V t z * familyBlock V s w = familyBlock V (fun c ↦ t c * s c) (z * w) := by
  ext x
  rw [mul_apply_eq_comp, familyBlock_apply t]
  simp only [adjoint_familyBlock hV]
  rw [familyBlock_apply, familyBlock_apply, smul_add, Finset.smul_sum, add_assoc,
    ← Finset.sum_add_distrib, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← map_smul, ← map_add, mul_apply_eq_comp, smul_sub, smul_smul]
  congr 1
  abel

/-- The adjoint of a block operator. -/
theorem familyBlock_star (t : ∀ c, L c →L[ℂ] L c) (z : ℂ) :
    star (familyBlock V t z) = familyBlock V (fun c ↦ star (t c)) (star z) := by
  simp only [familyBlock, star_eq_adjoint, map_add, map_sum, adjoint_comp, adjoint_adjoint]
  simp only [← star_eq_adjoint, star_sub, star_smul, star_one]
  rfl

/-- A common bound of the blocks and the scalar bounds the block operator. -/
theorem norm_familyBlock_le (hV : OrthogonalFamily ℂ L V) {t : ∀ c, L c →L[ℂ] L c} {z : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (ht : ∀ c, ‖t c‖ ≤ M) (hz : ‖z‖ ≤ M) : ‖familyBlock V t z‖ ≤ M := by
  have pyth (a : R) (ha : ∀ c, adjoint (V c).toContinuousLinearMap a = 0) (η : ∀ c, L c) :
      ‖a + ∑ c, V c (η c)‖ ^ 2 = ‖a‖ ^ 2 + ∑ c, ‖η c‖ ^ 2 := by
    rw [← hV.norm_sum, @norm_add_sq ℂ, inner_sum, Finset.sum_eq_zero fun c _ ↦ ?_]
    · simp
    · have := adjoint_inner_left (V c).toContinuousLinearMap (η c) a
      rw [ha, inner_zero_left] at this
      exact this.symm
  refine opNorm_le_bound _ hM fun x ↦ ?_
  let η (c) := adjoint (V c).toContinuousLinearMap x
  let a := x - ∑ c, V c (η c)
  have ha (c) : adjoint (V c).toContinuousLinearMap a = 0 := by
    rw [map_sub, adjoint_sum hV]; exact sub_self _
  have hx : x = a + ∑ c, V c (η c) := (sub_add_cancel _ _).symm
  have hb : familyBlock V t z x = z • a + ∑ c, V c (t c (η c)) := by
    rw [familyBlock_apply]
    simp only [a, smul_sub, Finset.smul_sum, map_sub, map_smul, Finset.sum_sub_distrib]
    abel
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hb, pyth _ (fun c ↦ by rw [map_smul, ha, smul_zero]), mul_pow]
  conv_rhs => rw [hx, pyth a ha, mul_add, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun c _ ↦ ?_)
  · rw [norm_smul, mul_pow]; gcongr
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((t c).le_of_opNorm_le (ht c) _) 2

end CftAnyons
