/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Diagonal operators on Hilbert sums -/

@[expose] public section

namespace lp

open scoped ENNReal InnerProductSpace

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]

/-- A uniformly bounded family of operators acts coordinatewise on the Hilbert sum. -/
noncomputable def diagonal (A : ∀ i, E i →L[𝕜] E i) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i, ‖A i‖ ≤ c) : lp E 2 →L[𝕜] lp E 2 :=
  let bound (x : lp E 2) (i : ι) : ‖A i (x i)‖ ≤ ‖((c : 𝕜) • x) i‖ := by
    simpa [lp.coeFn_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc] using
      (A i).le_of_opNorm_le (hA i) (x i)
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ A i (x i), (lp.memℓp ((c : 𝕜) • x)).mono' (bound x)⟩
      map_add' := fun x y ↦ lp.ext (funext fun i ↦ (A i).map_add (x i) (y i))
      map_smul' := fun r x ↦ lp.ext (funext fun i ↦ (A i).map_smul r (x i)) }
    c fun x ↦ by
      calc
        _ ≤ ‖(c : 𝕜) • x‖ := lp.norm_mono (by norm_num) (bound x)
        _ = c * ‖x‖ := by rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]

/-- Evaluation of a diagonal operator at a coordinate. -/
@[simp] theorem diagonal_apply (A : ∀ i, E i →L[𝕜] E i) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i, ‖A i‖ ≤ c) (x : lp E 2) (i : ι) : diagonal A hc hA x i = A i (x i) := rfl

/-- The diagonal operator has norm at most any common bound on the component norms. -/
theorem norm_diagonal_le (A : ∀ i, E i →L[𝕜] E i) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i, ‖A i‖ ≤ c) : ‖diagonal A hc hA‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ calc
    _ ≤ ‖(c : 𝕜) • x‖ := lp.norm_mono (by norm_num) fun i ↦ by
      simpa [lp.coeFn_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc] using
        (A i).le_of_opNorm_le (hA i) (x i)
    _ = c * ‖x‖ := by rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]

open Classical in
/-- The `(i,j)` block of an operator on a Hilbert sum. -/
noncomputable def operatorBlock (T : lp E 2 →L[𝕜] lp E 2) (i j : ι) : E j →L[𝕜] E i :=
  lp.evalCLM 𝕜 E 2 i ∘L T ∘L lp.singleContinuousLinearMap 𝕜 E 2 j

open Classical in
/-- The block of an operator is the component of its action on a single summand. -/
@[simp] theorem operatorBlock_apply (T : lp E 2 →L[𝕜] lp E 2) (i j : ι) (x : E j) :
    operatorBlock T i j x = (T (lp.single 2 j x)) i := rfl

/-- Each block has norm bounded by the norm of the operator. -/
theorem norm_operatorBlock_le (T : lp E 2 →L[𝕜] lp E 2) (i j : ι) :
    ‖operatorBlock T i j‖ ≤ ‖T‖ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [operatorBlock_apply]
  calc
    _ ≤ ‖T (lp.single 2 j x)‖ := lp.norm_apply_le_norm (by norm_num) _ i
    _ ≤ ‖T‖ * ‖lp.single 2 j x‖ := T.le_opNorm _
    _ = _ := by rw [lp.norm_single (by norm_num)]

/-- Operators on the Hilbert sum are determined by their blocks. -/
theorem ext_operatorBlock {T S : lp E 2 →L[𝕜] lp E 2}
    (h : ∀ i j, operatorBlock T i j = operatorBlock S i j) : T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num)
  intro j
  exact ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun i ↦
    DFunLike.congr_fun (h i j) x)

/-- The diagonal blocks of the diagonal operator are the given components. -/
@[simp] theorem operatorBlock_diagonal_same (A : ∀ i, E i →L[𝕜] E i) {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ i, ‖A i‖ ≤ c) (i : ι) :
    operatorBlock (diagonal A hc hA) i i = A i := by
  ext x
  simp

/-- The off-diagonal blocks of a diagonal operator vanish. -/
theorem operatorBlock_diagonal_ne (A : ∀ i, E i →L[𝕜] E i) {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ i, ‖A i‖ ≤ c) {i j : ι} (hij : i ≠ j) :
    operatorBlock (diagonal A hc hA) i j = 0 := by
  classical
  ext x
  rw [operatorBlock_apply, diagonal_apply, lp.single_apply_ne _ _ _ hij, map_zero]
  rfl

/-- A diagonal operator dominates the norm of each component. -/
theorem norm_le_norm_diagonal (A : ∀ i, E i →L[𝕜] E i) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i, ‖A i‖ ≤ c) (i : ι) : ‖A i‖ ≤ ‖diagonal A hc hA‖ := by
  simpa only [operatorBlock_diagonal_same] using norm_operatorBlock_le (diagonal A hc hA) i i

/-- An operator with vanishing off-diagonal blocks is the diagonal of its blocks. -/
theorem eq_diagonal_of_operatorBlock_eq_zero (T : lp E 2 →L[𝕜] lp E 2)
    (hT : ∀ i j, i ≠ j → operatorBlock T i j = 0) :
    T = diagonal (fun i ↦ operatorBlock T i i) (norm_nonneg T)
      (fun i ↦ norm_operatorBlock_le T i i) := by
  apply ext_operatorBlock
  intro i j
  by_cases hij : i = j
  · subst j
    rw [operatorBlock_diagonal_same]
  · rw [operatorBlock_diagonal_ne _ _ _ hij, hT i j hij]

/-- The product of diagonal operators acts by the coordinatewise products. -/
theorem diagonal_mul_diagonal (A B : ∀ i, E i →L[𝕜] E i) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ i, ‖A i‖ ≤ a) (hB : ∀ i, ‖B i‖ ≤ b) :
    diagonal A ha hA * diagonal B hb hB =
      diagonal (fun i ↦ A i * B i) (mul_nonneg ha hb)
        (fun i ↦ (norm_mul_le _ _).trans (mul_le_mul (hA i) (hB i) (norm_nonneg _) ha)) := by
  ext x i
  rfl

/-- The diagonal of the identity operators is the identity. -/
theorem diagonal_one :
    diagonal (fun i ↦ (1 : E i →L[𝕜] E i)) zero_le_one
      (fun _ ↦ ContinuousLinearMap.norm_id_le) = (1 : lp E 2 →L[𝕜] lp E 2) := by
  ext x i
  rfl

variable [∀ i, CompleteSpace (E i)]

/-- Taking the adjoint exchanges the two indices and takes the adjoint of the block. -/
theorem operatorBlock_adjoint (T : lp E 2 →L[𝕜] lp E 2) (i j : ι) :
    operatorBlock T.adjoint i j = (operatorBlock T j i).adjoint := by
  classical
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ ?_
  simp only [operatorBlock_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [← lp.inner_single_left, ContinuousLinearMap.adjoint_inner_right, lp.inner_single_right]

/-- The adjoint of a diagonal operator acts by the coordinatewise adjoints. -/
theorem adjoint_diagonal (A : ∀ i, E i →L[𝕜] E i) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i, ‖A i‖ ≤ c) :
    (diagonal A hc hA).adjoint =
      diagonal (fun i ↦ (A i).adjoint) hc (fun i ↦ by simpa using hA i) := by
  apply ext_operatorBlock
  intro i j
  rw [operatorBlock_adjoint]
  by_cases hij : i = j
  · subst j
    simp
  · rw [operatorBlock_diagonal_ne _ _ _ hij, operatorBlock_diagonal_ne _ _ _ (Ne.symm hij)]
    simp

end lp
