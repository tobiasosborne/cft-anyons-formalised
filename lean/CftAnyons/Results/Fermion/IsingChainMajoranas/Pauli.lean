/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.IsingChain
import CftAnyons.ForMathlib.EuclideanSpaceOperators

/-!
# The Pauli operators of a spin chain

The values of the operators `X j`, `Z j` and of the strings of spin directions at a word, and their
products. A string changes its sign when it passes `X i` exactly if it contains the site `i`.
-/

public section

open ContinuousLinearMap Finset EuclideanSpace

namespace CftAnyons

variable {n : ℕ} [NeZero n]

/-- The values of a linear map given on the basis of words. `db: spin-word-space` -/
private theorem constr_basisFun_apply (f : (ZMod n → Fin 2) → SpinWords n 2) (ξ : SpinWords n 2)
    (w : ZMod n → Fin 2) :
    LinearMap.toContinuousLinearMap
      ((EuclideanSpace.basisFun (ZMod n → Fin 2) ℂ).toBasis.constr ℂ f) ξ w =
        ∑ v, ξ v * f v w := by
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.constr_apply_fintype, WithLp.ofLp_sum,
    Finset.sum_apply]
  simp

/-- The value of `X j ξ` at a word is the value of `ξ` at the word with the letter at `j` changed.
`db: pauli-x` -/
theorem pauliX_apply (j : ZMod n) (ξ : SpinWords n 2) (w : ZMod n → Fin 2) :
    pauliX n j ξ w = ξ (Function.update w j (1 - w j)) := by
  have hinv (v : ZMod n → Fin 2) :
      Function.update (Function.update v j (1 - v j)) j (1 - Function.update v j (1 - v j) j) =
        v := by simp
  rw [pauliX, constr_basisFun_apply, Finset.sum_eq_single (Function.update w j (1 - w j))]
  · simp
  · intro v _ hv
    have : w ≠ Function.update v j (1 - v j) := fun h ↦ hv (by rw [h, hinv])
    simp [this]
  · simp

/-- A string of spin directions multiplies the value at a word by a sign. `db: spin-string` -/
theorem spinString_apply (m : ℕ) (ξ : SpinWords n 2) (w : ZMod n → Fin 2) :
    spinString n m ξ w = (-1) ^ (∑ i : ZMod n, if i.val < m then (w i : ℕ) else 0) * ξ w := by
  rw [spinString, constr_basisFun_apply, Finset.sum_eq_single w]
  · simp [mul_comm]
  · intro v _ hv
    simp [hv.symm]
  · simp

/-- The operator `Z j` multiplies the value at a word by the sign of the letter at `j`.
`db: pauli-z` -/
theorem pauliZ_apply (j : ZMod n) (ξ : SpinWords n 2) (w : ZMod n → Fin 2) :
    pauliZ n j ξ w = (-1) ^ (w j : ℕ) * ξ w := by
  rw [pauliZ, constr_basisFun_apply, Finset.sum_eq_single w]
  · simp [mul_comm]
  · intro v _ hv
    simp [hv.symm]
  · simp

/-- `X j` has the square `1`. `db: pauli-x` -/
@[simp] theorem pauliX_mul_self (j : ZMod n) : pauliX n j * pauliX n j = 1 := by
  ext ξ w
  simp [pauliX_apply]

/-- The operators `X i` commute. `db: pauli-x` -/
theorem pauliX_mul_comm (i j : ZMod n) : pauliX n i * pauliX n j = pauliX n j * pauliX n i := by
  obtain rfl | h := eq_or_ne i j
  · rfl
  ext ξ w
  simp only [mul_apply_eq_comp, pauliX_apply, Function.update_of_ne h, Function.update_of_ne h.symm]
  rw [Function.update_comm h]

/-- `X j` is self-adjoint. `db: pauli-x` -/
theorem isSelfAdjoint_pauliX (j : ZMod n) : IsSelfAdjoint (pauliX n j) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro ξ η
  have hinv : Function.Involutive fun w : ZMod n → Fin 2 ↦ Function.update w j (1 - w j) :=
    fun w ↦ by simp
  simp only [PiLp.inner_apply, coe_coe, pauliX_apply]
  exact Fintype.sum_equiv hinv.toPerm _ _ fun w ↦ by simp

/-- The strings of spin directions commute. `db: spin-string` -/
theorem spinString_mul_comm (l m : ℕ) :
    spinString n l * spinString n m = spinString n m * spinString n l := by
  ext ξ w
  simp only [mul_apply_eq_comp, spinString_apply]
  ring

/-- A string of spin directions has the square `1`. `db: spin-string` -/
@[simp] theorem spinString_mul_self (m : ℕ) : spinString n m * spinString n m = 1 := by
  ext ξ w
  simp [spinString_apply, ← mul_assoc, ← mul_pow]

/-- A string of spin directions is self-adjoint. `db: spin-string` -/
theorem isSelfAdjoint_spinString (m : ℕ) : IsSelfAdjoint (spinString n m) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro ξ η
  simp only [PiLp.inner_apply, coe_coe, spinString_apply]
  exact Finset.sum_congr rfl fun w _ ↦ by simp; ring

/-- The empty string of spin directions is `1`. `db: spin-string` -/
@[simp] theorem spinString_zero : spinString n 0 = 1 := by
  ext ξ w
  simp [spinString_apply]

/-- A string of spin directions with one more site. `db: spin-string` -/
theorem spinString_succ {m : ℕ} (hm : m < n) :
    spinString n (m + 1) = spinString n m * pauliZ n (m : ℕ) := by
  ext ξ w
  simp only [mul_apply_eq_comp, spinString_apply, pauliZ_apply]
  rw [← mul_assoc, ← pow_add]
  congr 2
  rw [← Finset.add_sum_erase _ _ (mem_univ ((m : ℕ) : ZMod n)),
    ← Finset.add_sum_erase _ _ (mem_univ ((m : ℕ) : ZMod n)), ZMod.val_natCast_of_lt hm]
  simp only [lt_add_iff_pos_right, zero_lt_one, ite_true, lt_irrefl, ite_false, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have : i.val ≠ m := fun h ↦ (Finset.ne_of_mem_erase hi) (by rw [← h, ZMod.natCast_zmod_val])
  simp only [show i.val < m + 1 ↔ i.val < m by omega]

/-- A string passes `X i` with a sign if it contains the site `i`. `db: spin-string` -/
theorem spinString_mul_pauliX_of_lt {m : ℕ} {i : ZMod n} (h : i.val < m) :
    spinString n m * pauliX n i = -(pauliX n i * spinString n m) := by
  have h2 (a : Fin 2) : (-1 : ℂ) ^ (a : ℕ) = -(-1) ^ ((1 - a : Fin 2) : ℕ) := by
    fin_cases a <;> simp
  have hs (w : ZMod n → Fin 2) :
      (∑ k ∈ univ.erase i, if k.val < m then (Function.update w i (1 - w i) k : ℕ) else 0) =
        ∑ k ∈ univ.erase i, if k.val < m then (w k : ℕ) else 0 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  ext ξ w
  simp only [mul_apply_eq_comp, neg_apply, PiLp.neg_apply, spinString_apply, pauliX_apply]
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i), hs,
    ite_eq_left h, ite_eq_left h, Function.update_self, pow_add, pow_add, h2 (w i)]
  ring

/-- A string passes `X i` without a sign if it does not contain the site `i`. `db: spin-string` -/
theorem spinString_mul_pauliX_of_le {m : ℕ} {i : ZMod n} (h : m ≤ i.val) :
    spinString n m * pauliX n i = pauliX n i * spinString n m := by
  have hs (w : ZMod n → Fin 2) :
      (∑ k, if k.val < m then (Function.update w i (1 - w i) k : ℕ) else 0) =
        ∑ k, if k.val < m then (w k : ℕ) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      split_ifs with hk
      · rw [Function.update_of_ne (by rintro rfl; omega)]
      · rfl
  ext ξ w
  simp only [mul_apply_eq_comp, spinString_apply, pauliX_apply, hs]

/-- The product of all `Z j` anticommutes with every `X i`. `db: spin-string` -/
theorem spinString_self_mul_pauliX (i : ZMod n) :
    spinString n n * pauliX n i = -(pauliX n i * spinString n n) :=
  spinString_mul_pauliX_of_lt i.val_lt

/-- The product of all `Z j` commutes with every product of two operators `X i`.
`db: spin-string` -/
theorem spinString_self_mul_pauliX_mul_pauliX (i j : ZMod n) :
    spinString n n * (pauliX n i * pauliX n j) = pauliX n i * pauliX n j * spinString n n := by
  rw [← mul_assoc, spinString_self_mul_pauliX, neg_mul_op, mul_assoc, spinString_self_mul_pauliX,
    mul_neg_op, neg_neg, mul_assoc]

end CftAnyons
