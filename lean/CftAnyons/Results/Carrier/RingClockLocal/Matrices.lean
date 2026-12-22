/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate
public import CftAnyons.ForMathlib.FinRotate

/-!
# The matrices of the clock terms

Positivity, symmetry, size and period of the matrices on one and two decorated letters from which
the clock Hamiltonian of the ring is built. The matrices of the hopping and of the program are
bounded by one lemma: a relation with at most one partner on either side gives a contraction.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace CftAnyons.UnitChart

/-! ### The pair matrices and the mark cost -/

section Matching

variable {I J : Type*} [Fintype I] [Fintype J]

open Classical in
/-- A relation with at most one partner on either side gives a contraction. -/
private theorem sum_sq_matching_le (r : I → J → Prop) (h₁ : ∀ i j j', r i j → r i j' → j = j')
    (h₂ : ∀ i i' j, r i j → r i' j → i = i') (v : J → ℂ) :
    ∑ i, ‖∑ j, if r i j then v j else 0‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 := by
  have h (i : I) : ‖∑ j, if r i j then v j else 0‖ ^ 2 = ∑ j, if r i j then ‖v j‖ ^ 2 else 0 := by
    by_cases hi : ∃ j, r i j
    · obtain ⟨j, hj⟩ := hi
      rw [Finset.sum_eq_single j (fun k _ hk ↦ ite_eq_right fun hr ↦ hk (h₁ i k j hr hj))
          (by simp),
        Finset.sum_eq_single j (fun k _ hk ↦ ite_eq_right fun hr ↦ hk (h₁ i k j hr hj)) (by simp),
        ite_eq_left hj, ite_eq_left hj]
    · simp only [not_exists] at hi
      simp [hi]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : ∃ i, r i j
  · obtain ⟨i, hi⟩ := hj
    rw [Finset.sum_eq_single i (fun k _ hk ↦ ite_eq_right fun hr ↦ hk (h₂ k i j hr hi)) (by simp),
      ite_eq_left hi]
  · simp only [not_exists] at hj
    simp [hj]

end Matching

variable {n R : ℕ} {V : Type*} [Fintype V]

/-- The matrix of the selector pair is positive semidefinite. Auxiliary to
`module: ring-clock-local.selector`. -/
theorem selectorPair_posSemidef (δ : ℝ) :
    (selectorPair δ : Matrix (Fin 2 → Letter n R V) (Fin 2 → Letter n R V) ℂ).PosSemidef := by
  classical
  have hd : (Matrix.diagonal fun p : Fin 2 → Letter n R V ↦
      if (p 0).1.Adj (p 1).1 then (0 : ℂ) else 1).PosSemidef :=
    .diagonal fun p ↦ by dsimp only; split_ifs <;> simp
  let row (x : Fin 2 → Letter n R V) (b : ClockLetter Unit (n * R) × ClockLetter Unit (n * R))
      (y : Fin 2 → Letter n R V) : ℂ :=
    (if ((y 0).1, (y 1).1) = b ∧ List.ofFn (y 0).2.1 ++ List.ofFn (y 1).2.1 =
        List.ofFn (x 0).2.1 ++ List.ofFn (x 1).2.1 then 1 else 0) -
      (if y = x then (match (x 0).1 with | .B0 _ => (δ : ℂ) | _ => 1) else 0)
  have hs := Matrix.posSemidef_sum (R := ℂ) Finset.univ
    (x := fun x : Fin 2 → Letter n R V ↦
      ∑ b : ClockLetter Unit (n * R) × ClockLetter Unit (n * R),
        if ClockLetter.Move ((x 0).1, (x 1).1) b then
          Matrix.vecMulVec (star (row x b)) (row x b) else 0)
    fun x _ ↦ Matrix.posSemidef_sum _ fun b _ ↦ by
      split_ifs
      · exact Matrix.posSemidef_vecMulVec_star_self _
      · exact .zero
  convert hd.add hs using 1
  ext p q
  rw [Matrix.add_apply, Matrix.sum_apply, selectorPair]
  congr 1
  · rw [Matrix.diagonal_apply]
    by_cases hpq : p = q <;> by_cases ha : (p 0).1.Adj (p 1).1 <;> simp [hpq, ha]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> rfl

/-- The matrix of the hopping pair is Hermitian. Auxiliary to
`module: ring-clock-local.remainder`. -/
theorem hoppingPair_isHermitian :
    (hoppingPair : Matrix (Fin 2 → Letter n R V) (Fin 2 → Letter n R V) ℂ).IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply, hoppingPair, hoppingPair]
  simp only [star_sub, star_neg, apply_ite star, star_one, star_zero]
  ring

omit [Fintype V] in
/-- The matrix of the mark cost is Hermitian. Auxiliary to
`module: ring-clock-local.remainder`. -/
theorem markSite_isHermitian :
    (markSite : Matrix (Fin 1 → Letter n R V) (Fin 1 → Letter n R V) ℂ).IsHermitian := by
  classical
  ext p q
  rw [Matrix.conjTranspose_apply, markSite, markSite]
  by_cases h : p = q
  · subst h
    split_ifs
    · exact Complex.conj_ofReal _
    · simp
  · simp [h, Ne.symm h]

open Classical in
/-- The mark cost has norm at most `2`. Auxiliary to `module: ring-clock-local.remainder`. -/
theorem norm_markSite_le :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (markSite :
      Matrix (Fin 1 → Letter n R V) (Fin 1 → Letter n R V) ℂ))‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v ↦ ?_
  have hδ : 0 ≤ (((n * R : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
  have hδ' : (((n * R : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := by
    obtain h | h := Nat.eq_zero_or_pos (n * R)
    · simp [h]
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast h))
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖∑ q, markSite p q * v q‖ ≤ _
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [markSite, Ne.symm hq]) (by simp), norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [markSite]
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · simp

open Classical in
/-- The hopping pair has norm at most `1`. Auxiliary to `module: ring-clock-local.remainder`. -/
theorem norm_hoppingPair_le :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (hoppingPair :
      Matrix (Fin 2 → Letter n R V) (Fin 2 → Letter n R V) ℂ))‖ ≤ 1 := by
  let data (x : Fin 2 → Letter n R V) := List.ofFn (x 0).2.1 ++ List.ofFn (x 1).2.1
  let hops (x y : Fin 2 → Letter n R V) : Prop :=
    (x 0).1 = .B0 () ∧ (x 1).1 = .R ∧ (y 0).1 = .R ∧ (y 1).1 = .B0 () ∧ data x = data y
  -- the partner of a pair is determined by its letters and the two registers
  have huniq (x y : Fin 2 → Letter n R V) (a b : ClockLetter Unit (n * R))
      (ha : a = .B0 () ∨ a = .R) (hb : b = .B0 () ∨ b = .R)
      (hx₀ : (x 0).1 = a) (hx₁ : (x 1).1 = b) (hy₀ : (y 0).1 = a) (hy₁ : (y 1).1 = b)
      (h : data x = data y) : x = y := by
    have key : ∀ (l m l' m' : Letter n R V), l.1 = a → m.1 = b → l'.1 = a → m'.1 = b →
        List.ofFn l.2.1 ++ List.ofFn m.2.1 = List.ofFn l'.2.1 ++ List.ofFn m'.2.1 →
        l = l' ∧ m = m' := by
      rintro ⟨_, p, _⟩ ⟨_, q, _⟩ ⟨_, p', _⟩ ⟨_, q', _⟩ rfl rfl h₁ h₂ h
      dsimp only at h₁ h₂
      subst h₁ h₂
      obtain ⟨h, h'⟩ := List.append_inj h (by simp)
      obtain rfl := List.ofFn_injective h
      obtain rfl := List.ofFn_injective h'
      exact ⟨rfl, rfl⟩
    obtain ⟨h₀, h₁⟩ := key _ _ _ _ hx₀ hx₁ hy₀ hy₁ h
    funext i
    fin_cases i
    exacts [h₀, h₁]
  have hu (x y y' : Fin 2 → Letter n R V) (h : hops x y ∨ hops y x)
      (h' : hops x y' ∨ hops y' x) : y = y' := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ := h <;>
    obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ | ⟨k₁, k₂, k₃, k₄, k₅⟩ := h'
    · exact huniq _ _ _ _ (.inr rfl) (.inl rfl) h₃ h₄ k₃ k₄ (h₅.symm.trans k₅)
    · simp [h₁] at k₃
    · simp [h₃] at k₁
    · exact huniq _ _ _ _ (.inl rfl) (.inr rfl) h₁ h₂ k₁ k₂ (h₅.trans k₅.symm)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) (sum_sq_matching_le
    (fun p q ↦ hops p q ∨ hops q p) hu (fun x x' y h h' ↦ hu y x x' h.symm h'.symm) v))
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change ‖∑ q, hoppingPair p q * v q‖ ^ 2 = _
  rw [← norm_neg, ← Finset.sum_neg_distrib]
  refine congrArg (‖·‖ ^ 2) (Finset.sum_congr rfl fun q _ ↦ ?_)
  have hexcl (h : hops p q) (h' : hops q p) : False := by
    have := h.1.symm.trans h'.2.2.1
    simp at this
  change -((-(if hops p q then 1 else 0) - (if hops q p then 1 else 0)) * v q) = _
  by_cases h : hops p q <;> by_cases h' : hops q p
  · exact (hexcl h h').elim
  all_goals simp [h, h']

/-! ### The program -/

/-- The final heads. -/
private def IsFinal (l : Letter n R V) : Prop :=
  ∃ i hi hn, l.1 = .G () i hi hn ∧ i + 1 = n * R

/-- The stored word of a final head. -/
private def stored (l : Letter n R V) (a : Fin (n * R)) : Option V :=
  if h : a.val < payloadLength l.1 then l.2.1 ⟨a, h⟩ else none

omit [Fintype V] in
private theorem eq_of_stored_eq {l m : Letter n R V} (hl : IsFinal l) (hm : IsFinal m)
    (h : stored l = stored m) : l = m := by
  obtain ⟨_, x, hx⟩ := l
  obtain ⟨_, y, hy⟩ := m
  obtain ⟨i, hi, hn, rfl, hiN⟩ := hl
  obtain ⟨k, hk, hn', rfl, hkN⟩ := hm
  obtain rfl : i = k := by lia
  have : x = y := by
    funext a
    have ha : a.val < i + 1 := a.isLt
    have e := congrFun h ⟨a, by lia⟩
    exact (dite_eq_left ha).symm.trans (e.trans (dite_eq_left ha))
  subst this
  rfl

variable [DecidableEq V]

open Classical in
private theorem programSite_apply
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) (p q : Fin 1 → Letter n R V) :
    programSite K t p q = if IsFinal (p 0) ∧ IsFinal (q 0) then
      ((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
        ⟪(wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
            (EuclideanSpace.single (stored (q 0)) 1),
          K ((wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
            (EuclideanSpace.single (stored (p 0)) 1))⟫_ℂ else 0 := by
  rw [programSite]
  generalize p 0 = l
  generalize q 0 = m
  have hG (i hi hn) (x : Payload n R V (.G () i hi hn)) :
      IsFinal (⟨.G () i hi hn, x⟩ : Letter n R V) ↔ i + 1 = n * R :=
    ⟨fun ⟨_, _, _, h, h'⟩ ↦ by cases h; exact h', fun h ↦ ⟨i, hi, hn, rfl, h⟩⟩
  have hs (i hi hn) (x : Payload n R V (.G () i hi hn)) (h : i + 1 = n * R) :
      stored (⟨.G () i hi hn, x⟩ : Letter n R V) = fun a ↦ x.1 (Fin.cast h.symm a) := by
    funext a
    exact dite_eq_left (show a.val < i + 1 by lia)
  obtain ⟨a, x⟩ := l
  obtain ⟨c, y⟩ := m
  cases a with
  | G _ i hi hn =>
    cases c with
    | G _ k hk hn' =>
      by_cases h : i + 1 = n * R <;> by_cases h' : k + 1 = n * R
      · rw [ite_eq_left ⟨(hG ..).2 h, (hG ..).2 h'⟩, hs _ _ _ _ h, hs _ _ _ _ h']
        dsimp only
        rw [dite_eq_left h, dite_eq_left h']
      · rw [ite_eq_right fun e ↦ h' ((hG ..).1 e.2)]
        simp [h, h']
      · rw [ite_eq_right fun e ↦ h ((hG ..).1 e.1)]
        simp [h]
      · rw [ite_eq_right fun e ↦ h ((hG ..).1 e.1)]
        simp [h]
    | _ => simp [IsFinal]
  | _ => simp [IsFinal]

/-- The power `a` of the rotation adds `a` modulo `N`. Auxiliary to
`module: ring-clock-local.period`. -/
theorem val_finRotate_pow {N : ℕ} (a : ℕ) (j : Fin N) :
    ((finRotate N ^ a : Equiv.Perm (Fin N)) j : ℕ) = (j.val + a) % N := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod]
    rfl

omit [DecidableEq V] in
/-- The word shift on `N` letters has order dividing `N`. -/
private theorem wordShift_pow_self (N : ℕ) : wordShift N (Option V) ^ N = 1 := by
  classical
  have hp (k : ℕ) (w : Fin N → Option V) :
      (wordShift N (Option V) ^ k) (EuclideanSpace.single w 1) =
        EuclideanSpace.single (w ∘ (finRotate N ^ k).symm) 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change wordShift N (Option V) ((wordShift N (Option V) ^ k) _) = _
      rw [ih, wordShift_single, pow_succ']
      rfl
  have h1 : finRotate N ^ N = 1 := Equiv.ext fun j ↦ Fin.ext (by
    rw [val_finRotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rfl)
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply (EuclideanSpace.basisFun _ ℂ).toBasis.ext
  intro w
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  refine (hp N w).trans ?_
  rw [h1]
  rfl

omit [DecidableEq V] in
private theorem wordShift_pow_finRotate {N : ℕ} (t : Fin N) :
    wordShift N (Option V) ^ (finRotate N t : ℕ) = wordShift N (Option V) ^ (t + 1 : ℕ) := by
  rw [val_finRotate]
  exact (pow_eq_pow_mod _ (wordShift_pow_self N)).symm

variable {K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
  EuclideanSpace ℂ (Fin (n * R) → Option V)}

/-- The program of a self-adjoint operator is Hermitian at every site. Auxiliary to
`module: ring-clock-local.remainder`. -/
theorem programSite_isHermitian (hK : IsSelfAdjoint K) (t : Fin (n * R)) :
    (programSite K t).IsHermitian := by
  classical
  ext p q
  rw [Matrix.conjTranspose_apply, programSite_apply, programSite_apply]
  by_cases h : IsFinal (p 0) ∧ IsFinal (q 0)
  · rw [ite_eq_left h, ite_eq_left h.symm, star_mul']
    refine congrArg₂ (· * ·) (Complex.conj_ofReal _) ?_
    refine (inner_conj_symm _ _).trans ?_
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hK _ _
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm, star_zero]

/-- The program depends on the site only modulo the period of `K`. Auxiliary to
`module: ring-clock-local.period`. -/
theorem programSite_congr
    (hS : ∀ v, (wordShift (n * R) (Option V) ^ R) (K v) = K ((wordShift (n * R) (Option V) ^ R) v))
    {t t' : Fin (n * R)} (h : (t' : ℕ) = (t + R) % (n * R)) :
    (programSite K t' : Matrix (Fin 1 → Letter n R V) (Fin 1 → Letter n R V) ℂ) =
      programSite K t := by
  classical
  have e : wordShift (n * R) (Option V) ^ (finRotate (n * R) t' : ℕ) =
      wordShift (n * R) (Option V) ^ R * wordShift (n * R) (Option V) ^ (t + 1 : ℕ) := by
    rw [wordShift_pow_finRotate, ← pow_add, h,
      pow_eq_pow_mod (R + (t + 1)) (wordShift_pow_self _), pow_eq_pow_mod (_ % _ + 1)
        (wordShift_pow_self _), Nat.mod_add_mod]
    congr 2
    ring
  ext p q
  rw [programSite_apply, programSite_apply, e, wordShift_pow_finRotate]
  congr 2
  change ⟪(wordShift (n * R) (Option V) ^ R) _, K ((wordShift (n * R) (Option V) ^ R) _)⟫_ℂ = _
  rw [← hS, LinearIsometryEquiv.inner_map_map]
  rfl

open Classical in
/-- The program has norm at most `Z / δ ^ 2` times that of `K`. Auxiliary to
`module: ring-clock-local.remainder`. -/
theorem norm_programSite_le (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (programSite K t :
      Matrix (Fin 1 → Letter n R V) (Fin 1 → Letter n R V) ℂ))‖ ≤
      clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 * ‖K‖ := by
  set w : ℝ := clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 with hw
  have hw0 : 0 ≤ w := by rw [hw, clockNorm]; positivity
  let S := wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ)
  let W := Fin 1 → Letter n R V
  let A : EuclideanSpace ℂ W →L[ℂ] EuclideanSpace ℂ W :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (programSite K t))
  let F (u : EuclideanSpace ℂ W) : EuclideanSpace ℂ (Fin (n * R) → Option V) :=
    ∑ p : W, (if IsFinal (p 0) then star (u p) else 0) • EuclideanSpace.single (stored (p 0)) 1
  have hF (u : EuclideanSpace ℂ W) : ‖F u‖ ≤ ‖u‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have h := sum_sq_matching_le (fun (x : Fin (n * R) → Option V) (p : W) ↦
      IsFinal (p 0) ∧ x = stored (p 0))
      (fun x p q hp hq ↦ funext fun i ↦ by
        rw [Subsingleton.elim i 0]
        exact eq_of_stored_eq hp.1 hq.1 (hp.2.symm.trans hq.2))
      (fun x y p hx hy ↦ hx.2.trans hy.2.symm) fun p ↦ star (u p)
    simp only [norm_star] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)) h
    refine congrArg (‖·‖ ^ 2) ?_
    rw [PiLp.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : IsFinal (p 0) <;> by_cases hx : x = stored (p 0) <;> simp [hp, hx]
  have hin (u v : EuclideanSpace ℂ W) :
      ⟪u, A v⟫_ℂ = (w : ℂ) * ⟪S (F v), K (S (F u))⟫_ℂ := by
    simp only [F, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    rw [PiLp.inner_apply]
    change ∑ p, inner ℂ (u p) (∑ q, programSite K t p q * v q) = _
    simp only [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [programSite_apply]
    by_cases hp : IsFinal (p 0) <;> by_cases hq : IsFinal (q 0)
    · simp only [hp, hq, and_self, ite_true, RCLike.inner_apply, RCLike.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    all_goals simp [hp, hq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set y := A v with hy
  have h : ‖y‖ * ‖y‖ ≤ w * ‖K‖ * ‖v‖ * ‖y‖ := by
    rw [← sq, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    refine (RCLike.re_le_norm _).trans ?_
    conv_lhs => rw [hy, hin]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
    calc _ ≤ w * (‖S (F v)‖ * ‖K (S (F y))‖) := by gcongr; exact norm_inner_le_norm _ _
      _ ≤ w * (‖v‖ * (‖K‖ * ‖y‖)) := by
        gcongr
        · rw [LinearIsometryEquiv.norm_map]; exact hF v
        · refine (K.le_opNorm _).trans ?_
          gcongr
          rw [LinearIsometryEquiv.norm_map]; exact hF y
      _ = _ := by ring
  obtain h0 | h0 := (norm_nonneg y).eq_or_lt
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h h0

/-! ### The numbers -/

/-- The number `Z` lies between `1` and `3 / 2`. Auxiliary to
`module: ring-clock-local.remainder`. -/
theorem clockNorm_bounds {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ clockNorm N ∧ clockNorm N ≤ 3 / 2 := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (2 : ℝ) ^ 3 * N ≤ N ^ 4 := by
    calc (2 : ℝ) ^ 3 * N ≤ (N : ℝ) ^ 3 * N := by gcongr
      _ = _ := by ring
  rw [clockNorm, Nat.cast_sub (by lia)]
  push_cast
  have e : ((N : ℝ) + (N - 1)) * (((N : ℝ) ^ 2)⁻¹) ^ 2 = (2 * N - 1) / N ^ 4 := by
    field_simp
    ring
  rw [e]
  have h0 : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
  constructor
  · have : 0 ≤ (2 * (N : ℝ) - 1) / N ^ 4 := div_nonneg (by linarith) h0.le
    linarith
  · have : (2 * (N : ℝ) - 1) / N ^ 4 ≤ 1 / 2 := by
      rw [div_le_iff₀ h0]
      linarith
    linarith

end CftAnyons.UnitChart
