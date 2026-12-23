/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LinkInteraction
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Weyl operators on words

The Weyl operators of the index words are unitary, multiply up to a phase, and expand every operator
on the words. The product of the Weyl operators at the letters of a list without repetition is the
Weyl operator of the whole index word.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

noncomputable section

section Monomial

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- Bounded operators that agree on the basis vectors are equal. -/
theorem clm_ext_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : EuclideanSpace ℂ ι →L[ℂ] F}
    (h : ∀ x, S (EuclideanSpace.single x 1) = T (EuclideanSpace.single x 1)) : S = T := by
  have := Fintype.ofFinite ι
  exact ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun ι ℂ).toBasis.ext fun x ↦ by
    simpa using h x)

omit [Finite ι]
variable [Fintype ι]

/-- The action of a monomial operator on a basis vector. -/
theorem monomialOp_single (f : ι → ι) (c : ι → ℂ) (x : ι) :
    monomialOp f c (EuclideanSpace.single x 1) = c x • EuclideanSpace.single (f x) 1 := by
  have h := (EuclideanSpace.basisFun ι ℂ).toBasis.constr_basis ℂ
    (fun x ↦ c x • EuclideanSpace.single (f x) (1 : ℂ)) x
  rwa [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h

/-- The coordinates of a vector in the range of an adjoint. -/
theorem adjoint_apply_coord {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (T : EuclideanSpace ℂ ι →L[ℂ] F) (v : F) (y : ι) :
    (adjoint T v) y = ⟪T (EuclideanSpace.single y 1), v⟫_ℂ := by
  rw [← adjoint_inner_right, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- A monomial operator of an injective map with phases is an isometry. -/
theorem adjoint_monomialOp_mul_self {f : ι → ι} (hf : Function.Injective f) {c : ι → ℂ}
    (hc : ∀ x, ‖c x‖ = 1) : adjoint (monomialOp f c) * monomialOp f c = 1 := by
  refine clm_ext_single fun x ↦ ?_
  ext y
  rw [mul_apply_eq_comp, adjoint_apply_coord, monomialOp_single, monomialOp_single,
    inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
    map_one, one_mul]
  change _ = (EuclideanSpace.single x (1 : ℂ)) y
  rw [PiLp.single_apply]
  by_cases h : y = x
  · subst h
    simp [Complex.conj_mul', hc]
  · simp [h, hf.eq_iff]

end Monomial

section Weyl

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem weylPhase_eq_pow (h : Fin d × Fin d) (x : Fin d) :
    weylPhase h x = Complex.exp (2 * Real.pi * Complex.I / d) ^ (h.2.val * x.val) := by
  rw [← Complex.exp_nat_mul, weylPhase]
  congr 1
  push_cast
  ring

variable (d) in
private theorem root_pow : Complex.exp (2 * Real.pi * Complex.I / d) ^ d = 1 :=
  (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).pow_eq_one

/-- Weyl phases have absolute value one. -/
theorem norm_weylPhase (h : Fin d × Fin d) (x : Fin d) : ‖weylPhase h x‖ = 1 := by
  rw [weylPhase_eq_pow, norm_pow, Complex.norm_eq_one_of_pow_eq_one (root_pow d) (NeZero.ne d),
    one_pow]

/-- Weyl phases are multiplicative in the letter. -/
theorem weylPhase_add_right (h : Fin d × Fin d) (x y : Fin d) :
    weylPhase h (x + y) = weylPhase h x * weylPhase h y := by
  rw [weylPhase_eq_pow, weylPhase_eq_pow, weylPhase_eq_pow, ← pow_add, ← mul_add, Fin.val_add,
    pow_mul', pow_mul', ← pow_eq_pow_mod _ (root_pow d)]

/-- Weyl phases are multiplicative in the index. -/
theorem weylPhase_add_left (h h' : Fin d × Fin d) (x : Fin d) :
    weylPhase (h + h') x = weylPhase h x * weylPhase h' x := by
  rw [weylPhase_eq_pow, weylPhase_eq_pow, weylPhase_eq_pow, ← pow_add, ← add_mul, Prod.snd_add,
    Fin.val_add, pow_mul, pow_mul, ← pow_eq_pow_mod _ (root_pow d)]

@[simp]
theorem weylPhase_zero_left (x : Fin d) : weylPhase 0 x = 1 := by simp [weylPhase]

@[simp]
theorem weylPhase_zero_right (h : Fin d × Fin d) : weylPhase h 0 = 1 := by simp [weylPhase]

/-- The orthogonality of the characters of the letters. -/
theorem sum_star_weylPhase_mul (a x y : Fin d) :
    ∑ b, star (weylPhase (a, b) y) * weylPhase (a, b) x = if x = y then (d : ℂ) else 0 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / d) with hζ
  have hn (k : ℕ) : star (ζ ^ k) * ζ ^ k = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_pow,
      Complex.norm_eq_one_of_pow_eq_one (root_pow d) (NeZero.ne d)]
    simp
  have hs (b : Fin d) : star (weylPhase (a, b) y) * weylPhase (a, b) x =
      (star (ζ ^ y.val) * ζ ^ x.val) ^ b.val := by
    rw [weylPhase_eq_pow, weylPhase_eq_pow, ← hζ, mul_pow, ← star_pow, ← pow_mul, ← pow_mul,
      mul_comm y.val, mul_comm x.val]
  simp only [hs]
  rw [Fin.sum_univ_eq_sum_range fun k ↦ (star (ζ ^ y.val) * ζ ^ x.val) ^ k]
  split_ifs with h
  · subst h
    simp only [hn, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have h1 : star (ζ ^ y.val) * ζ ^ x.val ≠ 1 := fun h1 ↦ h (Fin.ext
      ((Complex.isPrimitiveRoot_exp d (NeZero.ne d)).pow_inj x.isLt y.isLt (by
        have h2 := congrArg (ζ ^ y.val * ·) h1
        have h3 := hn y.val
        rw [mul_comm] at h3
        simpa only [← mul_assoc, h3, one_mul, mul_one] using h2)))
    rw [geom_sum_eq h1, mul_pow, ← star_pow, pow_right_comm, root_pow, ← pow_mul, mul_comm x.val,
      pow_mul, root_pow]
    simp

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [NeZero d] in
/-- The action of a Weyl operator on a basis vector. -/
theorem weylWord_single (h : V → Fin d × Fin d) (x : V → Fin d) :
    weylWord h (EuclideanSpace.single x 1) =
      (∏ v, weylPhase (h v) (x v)) • EuclideanSpace.single (fun v ↦ x v + (h v).1) 1 :=
  monomialOp_single _ _ _

/-- The Weyl operators multiply up to a phase. -/
theorem weylWord_mul (h h' : V → Fin d × Fin d) :
    weylWord h * weylWord h' = (∏ v, weylPhase (h v) (h' v).1) • weylWord (h + h') := by
  refine clm_ext_single fun x ↦ ?_
  rw [mul_apply_eq_comp, weylWord_single, map_smul, weylWord_single, smul_smul, smul_apply,
    weylWord_single, smul_smul, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [weylPhase_add_right, Pi.add_apply, weylPhase_add_left]
    ring
  · congr 1
    funext v
    simp only [Pi.add_apply, Prod.fst_add]
    abel

variable (V d) in
/-- The Weyl operator of the zero word is the identity. -/
theorem weylWord_zero : weylWord (0 : V → Fin d × Fin d) = 1 :=
  clm_ext_single fun x ↦ by simp [weylWord_single]

/-- The Weyl operators are isometries. -/
theorem adjoint_weylWord_mul_self (h : V → Fin d × Fin d) :
    adjoint (weylWord h) * weylWord h = 1 :=
  adjoint_monomialOp_mul_self (fun x y hxy ↦ funext fun v ↦ add_right_cancel (congrFun hxy v))
    fun x ↦ by simp [norm_prod, norm_weylPhase]

/-- The adjoint of a Weyl operator is the Weyl operator of the negative word up to a phase. -/
theorem adjoint_weylWord (h : V → Fin d × Fin d) :
    ∃ z : ℂ, adjoint (weylWord h) = z • weylWord (-h) := by
  set z := ∏ v, weylPhase (h v) (-h v).1
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ ↦ by
    rw [← norm_ne_zero_iff, norm_weylPhase]; exact one_ne_zero
  have hm : weylWord h * weylWord (-h) = z • 1 := by
    rw [weylWord_mul, add_neg_cancel, weylWord_zero]; rfl
  refine ⟨z⁻¹, ?_⟩
  calc adjoint (weylWord h) = z⁻¹ • (adjoint (weylWord h) * (z • 1)) := by
        rw [mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ hz, one_smul]
    _ = z⁻¹ • weylWord (-h) := by rw [← hm, ← mul_assoc, adjoint_weylWord_mul_self, one_mul]

/-- The Weyl operators are unitary. -/
theorem weylWord_mul_adjoint_self (h : V → Fin d × Fin d) :
    weylWord h * adjoint (weylWord h) = 1 := by
  obtain ⟨z, hz⟩ := adjoint_weylWord h
  obtain ⟨z', hz'⟩ : ∃ z' : ℂ, weylWord h * adjoint (weylWord h) = z' • 1 := by
    rw [hz, mul_smul_comm, weylWord_mul, add_neg_cancel, weylWord_zero, smul_smul]
    exact ⟨_, rfl⟩
  have h1 : z' • weylWord h = weylWord h := by
    calc z' • weylWord h = (z' • 1) * weylWord h := by rw [smul_mul_assoc, one_mul]
      _ = weylWord h := by rw [← hz', mul_assoc, adjoint_weylWord_mul_self, mul_one]
  have h2 := congrArg (adjoint (weylWord h) * ·) h1
  simp only [mul_smul_comm, adjoint_weylWord_mul_self] at h2
  rw [hz', h2]

/-- Every operator on the words is the sum of its Weyl coefficients times the Weyl operators. -/
theorem sum_weylCoeff_smul (K : EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d)) :
    ∑ h, weylCoeff K h • weylWord h = K := by
  have hc (h : V → Fin d × Fin d) : weylCoeff K h = ((d : ℂ) ^ Fintype.card V)⁻¹ *
      ∑ y : V → Fin d, (∏ v, star (weylPhase (h v) (y v))) *
        K (EuclideanSpace.single y 1) (fun v ↦ y v + (h v).1) := by
    rw [weylCoeff, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun _ ℂ), div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [EuclideanSpace.basisFun_apply, coe_coe, comp_apply, adjoint_inner_right,
      weylWord_single, inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
      map_prod, Complex.star_def]
  have hd : (d : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have hs (a x y : V → Fin d) : ∑ b : V → Fin d, (∏ v, star (weylPhase (a v, b v) (y v))) *
      ∏ v, weylPhase (a v, b v) (x v) = if x = y then (d : ℂ) ^ Fintype.card V else 0 := by
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ ↦ Finset.univ)
      fun v b ↦ star (weylPhase (a v, b) (y v)) * weylPhase (a v, b) (x v)]
    simp only [sum_star_weylPhase_mul]
    split_ifs with h
    · simp [h]
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)
  refine clm_ext_single fun x ↦ ?_
  ext z
  rw [sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ← (Equiv.arrowProdEquivProdArrow V (fun _ ↦ Fin d) fun _ ↦ Fin d).symm.sum_comp,
    Fintype.sum_prod_type]
  calc _ = ∑ a : V → Fin d, ((d : ℂ) ^ Fintype.card V)⁻¹ * ∑ y : V → Fin d,
        (∑ b : V → Fin d, (∏ v, star (weylPhase (a v, b v) (y v))) *
          ∏ v, weylPhase (a v, b v) (x v)) * (K (EuclideanSpace.single y 1) (fun v ↦ y v + a v) *
            if z = fun v ↦ x v + a v then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [smul_apply, hc, weylWord_single]
        simp only [Equiv.arrowProdEquivProdArrow_symm_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ a : V → Fin d, K (EuclideanSpace.single x 1) (fun v ↦ x v + a v) *
          if z = fun v ↦ x v + a v then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [hs, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    _ = _ := by
        rw [Finset.sum_eq_single (z - x)]
        · simp
        · intro a _ ha
          rw [ite_eq_right, mul_zero]
          rintro rfl
          exact ha (by ext v; simp)
        · simp

omit [NeZero d] in
/-- A scalar in every factor of an ordered product. -/
theorem prod_reverse_smul {α : Type*} (c : ℂ)
    (f : α → EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d)) (L : List α) :
    (L.map fun v ↦ c • f v).reverse.prod = c ^ L.length • (L.map f).reverse.prod := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, ih, List.prod_singleton,
      smul_mul_smul_comm, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      List.length_cons, pow_succ]

/-- The product of the Weyl operators at the letters of a list without repetition. The first letter
of the list acts first. -/
theorem prod_reverse_weylWord (h : V → Fin d × Fin d) {L : List V} (hL : L.Nodup) :
    (L.map fun v ↦ weylWord (Pi.single v (h v))).reverse.prod =
      weylWord fun v ↦ if v ∈ L then h v else 0 := by
  induction L with
  | nil => exact (weylWord_zero d V).symm.trans (congrArg weylWord (funext fun v ↦ by simp))
  | cons v L ih =>
    obtain ⟨hv, hL⟩ := List.nodup_cons.1 hL
    rw [List.map_cons, List.reverse_cons, List.prod_append, ih hL, List.prod_singleton,
      weylWord_mul, Finset.prod_eq_one, one_smul]
    · congr 1
      funext u
      by_cases hu : u = v
      · subst hu; simp [hv]
      · simp [hu]
    · intro u _
      by_cases hu : u = v
      · subst hu; simp [hv]
      · simp [hu]

/-- The product of the adjoint Weyl operators at the letters of a list without repetition. -/
theorem prod_reverse_adjoint_weylWord (h : V → Fin d × Fin d) {L : List V} (hL : L.Nodup) :
    (L.map fun v ↦ adjoint (weylWord (Pi.single v (h v)))).reverse.prod =
      adjoint (weylWord fun v ↦ if v ∈ L then h v else 0) := by
  have hstar (l : List (EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d))) :
      (l.map fun T ↦ adjoint T).reverse.prod = adjoint l.prod := by
    induction l with
    | nil => simp [← star_eq_adjoint]
    | cons T l ih =>
      rw [List.map_cons, List.reverse_cons, List.prod_append, ih, List.prod_singleton,
        List.prod_cons]
      exact (star_mul T l.prod).symm
  have h1 := prod_reverse_weylWord h (List.nodup_reverse.2 hL)
  simp only [List.mem_reverse, List.map_reverse, List.reverse_reverse] at h1
  rw [← h1, ← hstar, List.map_map]
  rfl

end Weyl

end

end CftAnyons
