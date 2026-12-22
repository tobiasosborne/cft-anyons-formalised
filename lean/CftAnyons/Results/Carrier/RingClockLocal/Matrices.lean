/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ProgramSite
public import CftAnyons.ForMathlib.MatchingContraction

/-!
# The matrices of the clock terms

Positivity, symmetry and size of the matrices on one and two decorated letters from which the clock
Hamiltonian of the ring is built. The matrix of the program is in `CftAnyons.Defs.ProgramSite`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace CftAnyons.UnitChart

/-! ### The pair matrices and the mark cost -/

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

end CftAnyons.UnitChart
