/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.IsingChain
public import CftAnyons.Defs.MajoranaRing
import Mathlib.Data.Finset.Piecewise

/-!
# The critical Ising spin chain as two Majorana rings

The Jordan–Wigner operators of a chain of `n` spins are `2 n` self-adjoint anticommuting unitaries,
only the scalars commute with all of them, and the terms of the chain are products of two
neighbours. At the end of the chain the product of all `Z j` appears. So the chain is the critical
Majorana ring with a seam where this product is `1`, and the ring without a seam where it is `-1`.

All products follow from two facts. The operator with the number `x` is a multiple of the string of
the first `(x + 1) / 2` sites times `X (x / 2)`, and a string changes its sign when it passes `X i`
exactly if it contains the site `i`.
-/

public section

open ContinuousLinearMap Finset

namespace CftAnyons

variable {n : ℕ} [NeZero n]

/-! ### Signs and scalars of operators -/

section smul

/-! The negation and the scalar action that instance search finds for the operators on a
`EuclideanSpace` agree with those of the algebra of operators only up to unfolding, so `neg_mul` and
`smul_mul_assoc` do not apply. The few rules needed are shown on vectors. -/

variable (z : ℂ) (S T : SpinWords n 2 →L[ℂ] SpinWords n 2)

private theorem neg_mul_op : -S * T = -(S * T) := rfl

private theorem mul_neg_op : S * -T = -(S * T) :=
  ContinuousLinearMap.ext fun x ↦ map_neg S (T x)

private theorem smul_mul_op : z • S * T = z • (S * T) := rfl

private theorem mul_smul_op : S * z • T = z • (S * T) :=
  ContinuousLinearMap.ext fun x ↦ map_smul S z (T x)

private theorem I_smul_I_smul_op : Complex.I • Complex.I • T = -T :=
  ContinuousLinearMap.ext fun x ↦ show Complex.I • Complex.I • T x = -T x by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem smul_neg_op : z • -T = -(z • T) :=
  ContinuousLinearMap.ext fun x ↦ smul_neg z (T x)

private theorem commute_smul_op {S T : SpinWords n 2 →L[ℂ] SpinWords n 2} (h : Commute S T) :
    Commute S (z • T) := by
  rw [commute_iff_eq, mul_smul_op, h.eq, smul_mul_op]

private theorem isSelfAdjoint_I_smul_op {T : SpinWords n 2 →L[ℂ] SpinWords n 2}
    (h : star T = -T) : IsSelfAdjoint (Complex.I • T) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  have h' : inner ℂ (T x) y = -inner ℂ x (T y) := by
    rw [← adjoint_inner_right, ← star_eq_adjoint, h, neg_apply, inner_neg_right]
  change inner ℂ (Complex.I • T x) y = inner ℂ x (Complex.I • T y)
  rw [inner_smul_left, inner_smul_right, h', Complex.conj_I, neg_mul_neg]

end smul

/-! ### The Pauli operators -/

/-- The values of a linear map given on the basis of words. `db: spin-word-space` -/
private theorem constr_basisFun_apply (f : (ZMod n → Fin 2) → SpinWords n 2) (ξ : SpinWords n 2)
    (w : ZMod n → Fin 2) :
    LinearMap.toContinuousLinearMap
      ((EuclideanSpace.basisFun (ZMod n → Fin 2) ℂ).toBasis.constr ℂ f) ξ w = ∑ v, ξ v * f v w := by
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.constr_apply_fintype, WithLp.ofLp_sum,
    Finset.sum_apply]
  simp

/-- The value of `X j ξ` at a word is the value of `ξ` at the word with the letter at `j` changed.
`db: pauli-x` -/
theorem pauliX_apply (j : ZMod n) (ξ : SpinWords n 2) (w : ZMod n → Fin 2) :
    pauliX n j ξ w = ξ (Function.update w j (1 - w j)) := by
  have hinv (v : ZMod n → Fin 2) :
      Function.update (Function.update v j (1 - v j)) j (1 - Function.update v j (1 - v j) j) = v := by
    simp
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

/-- The product of two operators of the form string times `X`, where the second string contains the
site of the first `X`. `db: spin-string` -/
private theorem string_mul_string_of_lt (a : ℕ) {b i : ℕ} (hi : i < n) (hib : i < b) (k : ZMod n) :
    spinString n a * pauliX n i * (spinString n b * pauliX n k) =
      -(spinString n a * spinString n b * (pauliX n i * pauliX n k)) := by
  have h : pauliX n i * spinString n b = -(spinString n b * pauliX n i) := by
    rw [spinString_mul_pauliX_of_lt (by rwa [ZMod.val_natCast_of_lt hi]), neg_neg]
  rw [mul_assoc, ← mul_assoc (pauliX n i), h, neg_mul_op, mul_neg_op]
  simp only [mul_assoc]

/-- The product of two operators of the form string times `X`, where the second string does not
contain the site of the first `X`. `db: spin-string` -/
private theorem string_mul_string_of_le (a : ℕ) {b i : ℕ} (hi : i < n) (hib : b ≤ i) (k : ZMod n) :
    spinString n a * pauliX n i * (spinString n b * pauliX n k) =
      spinString n a * spinString n b * (pauliX n i * pauliX n k) := by
  have h : pauliX n i * spinString n b = spinString n b * pauliX n i := by
    rw [spinString_mul_pauliX_of_le (by rwa [ZMod.val_natCast_of_lt hi])]
  rw [mul_assoc, ← mul_assoc (pauliX n i), h]
  simp only [mul_assoc]

/-! ### The Jordan–Wigner operators -/

/-- The Jordan–Wigner operator with an even number. `db: chain-majorana` -/
theorem chainMajorana_two_mul (j : ℕ) :
    chainMajorana n (2 * j) = spinString n j * pauliX n (j : ℕ) := by
  simp [chainMajorana]

/-- The Jordan–Wigner operator with an odd number, written with the longer string.
`db: chain-majorana` -/
theorem chainMajorana_two_mul_add_one {j : ℕ} (hj : j < n) :
    chainMajorana n (2 * j + 1) = Complex.I • (spinString n (j + 1) * pauliX n (j : ℕ)) := by
  have hval := ZMod.val_natCast_of_lt hj
  have h : spinString n j * pauliX n (j : ℕ) * pauliZ n (j : ℕ) =
      -(spinString n (j + 1) * pauliX n (j : ℕ)) := by
    rw [spinString_mul_pauliX_of_lt (m := j + 1) (by omega), neg_neg, spinString_succ hj,
      spinString_mul_pauliX_of_le (by omega), mul_assoc]
  rw [chainMajorana, ite_eq_right (by simp), show (2 * j + 1) / 2 = j by omega, h]
  exact ContinuousLinearMap.ext fun x ↦ neg_smul_neg Complex.I _

/-- Every Jordan–Wigner operator is a multiple of a string times `X`. `db: chain-majorana` -/
private theorem exists_chainMajorana_eq {x : ℕ} (hx : x < 2 * n) : ∃ z : ℂ,
    chainMajorana n x = z • (spinString n ((x + 1) / 2) * pauliX n (x / 2 : ℕ)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' x
  · refine ⟨1, ?_⟩
    rw [chainMajorana_two_mul, show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega]
    exact ContinuousLinearMap.ext fun x ↦ (one_smul ℂ _).symm
  · refine ⟨Complex.I, ?_⟩
    rw [chainMajorana_two_mul_add_one (by omega), show (2 * j + 1 + 1) / 2 = j + 1 by omega,
      show (2 * j + 1) / 2 = j by omega]

/-- Two different Jordan–Wigner operators anticommute. `db: chain-majorana` -/
private theorem chainMajorana_anticomm {x y : ℕ} (hxy : x < y) (hy : y < 2 * n) :
    chainMajorana n x * chainMajorana n y = -(chainMajorana n y * chainMajorana n x) := by
  obtain ⟨z, hz⟩ := exists_chainMajorana_eq (hxy.trans hy)
  obtain ⟨z', hz'⟩ := exists_chainMajorana_eq hy
  rw [hz, hz', smul_mul_op, smul_mul_op, mul_smul_op, mul_smul_op,
    string_mul_string_of_lt _ (by omega) (by omega), string_mul_string_of_le _ (by omega)
    (by omega), spinString_mul_comm, pauliX_mul_comm, smul_neg_op, smul_neg_op, neg_inj]
  exact ContinuousLinearMap.ext fun x ↦ smul_comm z z' _

private theorem chainMajorana_mul_self {x : ℕ} (hx : x < 2 * n) :
    chainMajorana n x * chainMajorana n x = 1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' x
  · rw [chainMajorana_two_mul, string_mul_string_of_le _ (by omega) le_rfl, spinString_mul_self,
      pauliX_mul_self, mul_one]
  · rw [chainMajorana_two_mul_add_one (by omega), smul_mul_op, mul_smul_op, I_smul_I_smul_op,
      string_mul_string_of_lt _ (by omega) (by omega), neg_neg, spinString_mul_self,
      pauliX_mul_self, mul_one]

private theorem isSelfAdjoint_chainMajorana {x : ℕ} (hx : x < 2 * n) :
    IsSelfAdjoint (chainMajorana n x) := by
  have hstar (m : ℕ) (i : ZMod n) :
      star (spinString n m * pauliX n i) = pauliX n i * spinString n m := by
    rw [star_mul, (isSelfAdjoint_pauliX i).star_eq, (isSelfAdjoint_spinString m).star_eq]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' x
  · have hval := ZMod.val_natCast_of_lt (show j < n by omega)
    rw [chainMajorana_two_mul, IsSelfAdjoint, hstar, spinString_mul_pauliX_of_le (by omega)]
  · have hval := ZMod.val_natCast_of_lt (show j < n by omega)
    rw [chainMajorana_two_mul_add_one (by omega)]
    refine isSelfAdjoint_I_smul_op ?_
    rw [hstar, spinString_mul_pauliX_of_lt (by omega), neg_neg]

/-- The terms of the chain are products of two neighbouring Jordan–Wigner operators. At the end of
the chain the product of all `Z j` appears. `module: ising-chain-majoranas.pairs` -/
theorem chainMajorana_pairs (n : ℕ) [NeZero n] :
    (∀ i < n, Complex.I • (chainMajorana n (2 * i) * chainMajorana n (2 * i + 1)) =
      pauliZ n (i : ℕ)) ∧
    (∀ i, i + 1 < n → Complex.I • (chainMajorana n (2 * i + 1) * chainMajorana n (2 * i + 2)) =
      pauliX n (i : ℕ) * pauliX n (i + 1 : ℕ)) ∧
    Complex.I • (chainMajorana n (2 * n - 1) * chainMajorana n 0) =
      -(spinString n n * (pauliX n (n - 1 : ℕ) * pauliX n 0)) := by
  have hn := Nat.pos_of_neZero n
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · rw [chainMajorana_two_mul, chainMajorana_two_mul_add_one hi, mul_smul_op, I_smul_I_smul_op,
      string_mul_string_of_lt _ hi (by omega), neg_neg, pauliX_mul_self, mul_one,
      spinString_succ hi, ← mul_assoc, spinString_mul_self, one_mul]
  · rw [chainMajorana_two_mul_add_one (by omega), show 2 * i + 2 = 2 * (i + 1) by ring,
      chainMajorana_two_mul, smul_mul_op, I_smul_I_smul_op,
      string_mul_string_of_lt _ (by omega) (by omega), neg_neg, spinString_mul_self, one_mul]
  · have h0 := chainMajorana_two_mul (n := n) 0
    rw [mul_zero, spinString_zero, one_mul, Nat.cast_zero] at h0
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, chainMajorana_two_mul_add_one (by omega), h0,
      smul_mul_op, I_smul_I_smul_op, mul_assoc, Nat.sub_add_cancel hn]

/-! ### Irreducibility -/

/-- An operator that commutes with all `X j` and all `Z j` is a scalar. `db: pauli-x` -/
private theorem eq_smul_one_of_commute_pauli {T : SpinWords n 2 →L[ℂ] SpinWords n 2}
    (hX : ∀ j, Commute T (pauliX n j)) (hZ : ∀ j, Commute T (pauliZ n j)) : ∃ z : ℂ, T = z • 1 := by
  let e (w : ZMod n → Fin 2) : SpinWords n 2 := EuclideanSpace.single w 1
  have hdiag (v w) (hvw : v ≠ w) : T (e w) v = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hvw
    have he : pauliZ n j (e w) = ((-1 : ℂ) ^ (w j : ℕ)) • e w := by
      ext u
      obtain rfl | hu := eq_or_ne u w <;> simp [e, pauliZ_apply, *]
    have h := congrArg (fun ξ : SpinWords n 2 ↦ ξ v) (DFunLike.congr_fun (hZ j).eq (e w))
    simp only [mul_apply_eq_comp, he, map_smul, PiLp.smul_apply, smul_eq_mul, pauliZ_apply] at h
    refine (mul_eq_zero.mp (sub_mul (_ : ℂ) _ _ ▸ sub_eq_zero.mpr h)).resolve_left ?_
    generalize v j = a at hj
    generalize w j = b at hj
    fin_cases a <;> fin_cases b <;> simp at hj ⊢
    norm_num
  have hflip (w) (j) (a : Fin 2) : T (e (Function.update w j a)) (Function.update w j a) =
      T (e w) w := by
    obtain rfl | rfl : a = w j ∨ a = 1 - w j := by generalize w j = b; revert a b; decide
    · rw [Function.update_eq_self]
    · have he : pauliX n j (e w) = e (Function.update w j (1 - w j)) := by
        ext u
        have : Function.update u j (1 - u j) = w ↔ u = Function.update w j (1 - w j) :=
          ⟨fun h ↦ by rw [← h]; simp, fun h ↦ by rw [h]; simp⟩
        simp [e, pauliX_apply, this]
      have h := DFunLike.congr_fun (hX j).eq (e w)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, he] at h
      rw [h, pauliX_apply]
      simp
  have hconst (w) : T (e w) w = T (e 0) 0 := by
    suffices ∀ s : Finset (ZMod n), T (e (s.piecewise w 0)) (s.piecewise w 0) = T (e 0) 0 by
      simpa using this univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s _ ih => rw [Finset.piecewise_insert, hflip, ih]
  refine ⟨T (e 0) 0, ContinuousLinearMap.coe_injective ?_⟩
  refine (EuclideanSpace.basisFun (ZMod n → Fin 2) ℂ).toBasis.ext fun w ↦ ?_
  ext v
  obtain rfl | hvw := eq_or_ne v w
  · simpa [e] using hconst v
  · simpa [e, hvw] using hdiag v w hvw

/-- The Jordan–Wigner operators of a chain of `n` spins are self-adjoint anticommuting unitaries,
only the scalars commute with all of them, and the product of all `Z j` anticommutes with each.
`module: ising-chain-majoranas.relations` -/
theorem chainMajorana_relations (n : ℕ) [NeZero n] :
    (∀ x < 2 * n, IsSelfAdjoint (chainMajorana n x)) ∧
    (∀ x < 2 * n, ∀ y < 2 * n, chainMajorana n x * chainMajorana n y +
      chainMajorana n y * chainMajorana n x = if x = y then 2 else 0) ∧
    (∀ T : SpinWords n 2 →L[ℂ] SpinWords n 2, (∀ x < 2 * n, Commute T (chainMajorana n x)) →
      ∃ z : ℂ, T = z • 1) ∧
    IsSelfAdjoint (spinString n n) ∧ spinString n n * spinString n n = 1 ∧
    ∀ x < 2 * n, spinString n n * chainMajorana n x = -(chainMajorana n x * spinString n n) := by
  refine ⟨fun x ↦ isSelfAdjoint_chainMajorana, fun x hx y hy ↦ ?_, fun T hT ↦ ?_,
    isSelfAdjoint_spinString n, spinString_mul_self n, fun x hx ↦ ?_⟩
  · obtain h | rfl | h := lt_trichotomy x y
    · rw [chainMajorana_anticomm h hy, neg_add_cancel, ite_eq_right h.ne]
    · rw [chainMajorana_mul_self hx, ite_eq_left rfl, one_add_one_eq_two]
    · rw [chainMajorana_anticomm h hx, add_neg_cancel, ite_eq_right h.ne']
  · have hZ (j : ℕ) (hj : j < n) : Commute T (pauliZ n (j : ℕ)) := by
      rw [← (chainMajorana_pairs n).1 j hj]
      exact commute_smul_op _ ((hT _ (by omega)).mul_right (hT _ (by omega)))
    have hS (j : ℕ) (hj : j ≤ n) : Commute T (spinString n j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [spinString_succ (by omega)]
        exact (ih (by omega)).mul_right (hZ j (by omega))
    have hX (j : ℕ) (hj : j < n) : Commute T (pauliX n (j : ℕ)) := by
      rw [← one_mul (pauliX n (j : ℕ)), ← spinString_mul_self j, mul_assoc, ← chainMajorana_two_mul]
      exact (hS j hj.le).mul_right (hT _ (by omega))
    refine eq_smul_one_of_commute_pauli (fun j ↦ ?_) fun j ↦ ?_ <;>
      rw [← ZMod.natCast_zmod_val j]
    · exact hX _ j.val_lt
    · exact hZ _ j.val_lt
  · obtain ⟨z, hz⟩ := exists_chainMajorana_eq hx
    rw [hz, mul_smul_op, smul_mul_op, ← smul_neg_op, ← mul_assoc, spinString_mul_comm, mul_assoc,
      spinString_self_mul_pauliX, mul_neg_op, mul_assoc]

/-! ### The two rings -/

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ x ∈ range (2 * n), f x = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add_one, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- The chain is the ring with the seam where the product of all `Z j` is `1` and the ring without a
seam where it is `-1`. The scalar `n` is the difference of the two conventions for the energy.
`module: ising-chain-majoranas.split` -/
theorem isingChainHamiltonian_apply_eq (n : ℕ) [NeZero n]
    {γ : ℕ → SpinWords n 2 →L[ℂ] SpinWords n 2} (hγ : ∀ x < 2 * n, γ x = chainMajorana n x)
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : γ (2 * n) = -σ • γ 0) {ξ : SpinWords n 2}
    (hξ : spinString n n ξ = σ • ξ) :
    isingChainHamiltonian n ξ = majoranaRingHamiltonian (2 * n) γ ξ + (n : ℂ) • ξ := by
  obtain ⟨hZ, hX, hend⟩ := chainMajorana_pairs n
  have hσ2 : σ * σ = 1 := by obtain rfl | rfl := hσ <;> simp
  have hbond (i : ℕ) (hi : i < n) : Complex.I • γ (2 * i + 1) (γ (2 * i + 1 + 1) ξ) =
      pauliX n (i : ℕ) (pauliX n ((i : ℕ) + 1) ξ) := by
    obtain h | rfl : i + 1 < n ∨ n = i + 1 := by omega
    · rw [hγ _ (by omega), hγ _ (by omega)]
      simpa using DFunLike.congr_fun (hX i h) ξ
    · have h0 : ((i : ℕ) : ZMod (i + 1)) + 1 = 0 := by rw [← Nat.cast_succ, ZMod.natCast_self]
      have h := DFunLike.congr_fun hend ξ
      rw [spinString_self_mul_pauliX_mul_pauliX, Nat.add_sub_cancel] at h
      change Complex.I • chainMajorana (i + 1) (2 * i + 1) (chainMajorana (i + 1) 0 ξ) =
        -(pauliX (i + 1) (i : ℕ) (pauliX (i + 1) 0 (spinString (i + 1) (i + 1) ξ))) at h
      rw [hξ, map_smul, map_smul] at h
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hs, hγ 0 (by omega), hγ _ (by omega), h0,
        smul_apply, map_smul, smul_comm, h, smul_neg, neg_smul, neg_neg, smul_smul, hσ2, one_smul]
  have hsite (i : ℕ) (hi : i < n) :
      Complex.I • γ (2 * i) (γ (2 * i + 1) ξ) = pauliZ n (i : ℕ) ξ := by
    rw [hγ _ (by omega), hγ _ (by omega)]
    exact DFunLike.congr_fun (hZ i hi) ξ
  have hsum : ∑ i ∈ range n, (pauliX n (i : ℕ) (pauliX n ((i : ℕ) + 1) ξ) + pauliZ n (i : ℕ) ξ) =
      ∑ j : ZMod n, (pauliX n j (pauliX n (j + 1) ξ) + pauliZ n j ξ) :=
    Finset.sum_bij' (fun i _ ↦ (i : ZMod n)) (fun j _ ↦ j.val) (by simp)
      (fun j _ ↦ mem_range.mpr j.val_lt) (fun i hi ↦ ZMod.val_natCast_of_lt (mem_range.mp hi))
      (by simp) (by simp)
  have hH : isingChainHamiltonian n ξ =
      -(2⁻¹ : ℂ) • ∑ j : ZMod n, (pauliX n j (pauliX n (j + 1) ξ) + pauliZ n j ξ) := by
    simp [isingChainHamiltonian]
  have hR : majoranaRingHamiltonian (2 * n) γ ξ =
      -(2⁻¹ : ℂ) • ∑ x ∈ range (2 * n), (ξ + Complex.I • γ x (γ (x + 1) ξ)) := by
    simp [majoranaRingHamiltonian]
  have hterm : ∑ x ∈ range (2 * n), (ξ + Complex.I • γ x (γ (x + 1) ξ)) =
      n • (ξ + ξ) + ∑ j : ZMod n, (pauliX n j (pauliX n (j + 1) ξ) + pauliZ n j ξ) := by
    have hc : n • (ξ + ξ) = ∑ _i ∈ range n, (ξ + ξ) := by rw [sum_const, card_range]
    rw [sum_range_two_mul, ← hsum, hc, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hsite i (mem_range.mp hi), hbond i (mem_range.mp hi)]
    abel
  rw [hH, hR, hterm]
  module

end CftAnyons
