/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate
public import CftAnyons.ForMathlib.FinRotatePow
public import CftAnyons.ForMathlib.MatchingContraction

/-!
# The matrix of the program

The matrix `programSite K t` of the program of `K` is Hermitian for a self-adjoint `K`, depends on
the site only modulo the period of `K`, and has norm at most `Z / δ ^ 2` times that of `K`. The
number `Z` lies between `1` and `3 / 2`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace CftAnyons.UnitChart

variable {n R : ℕ} {V : Type*} [Fintype V]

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

/-- The program of a self-adjoint operator is Hermitian at every site. `db: program-site` -/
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

/-- The program depends on the site only modulo the period of `K`. `db: program-site` -/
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
/-- The program has norm at most `Z / δ ^ 2` times that of `K`. `db: program-site` -/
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

/-- The number `Z` lies between `1` and `3 / 2`. `db: clock-norm` -/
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
