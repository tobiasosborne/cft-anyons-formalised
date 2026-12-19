/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-! # The shortest normalized filter with a prescribed zero at minus one -/

@[expose] public section

open scoped LaurentPolynomial

namespace CftAnyons.LaurentPolynomial

open _root_.LaurentPolynomial

variable {K : Type*} [Field K]

private theorem coeff_one_add_T_mul (V : K[T;T⁻¹]) (l : ℤ) :
    ((1 + T 1) * V).coeff l = V.coeff l + V.coeff (l - 1) := by
  rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [← one_mul (T 1), ← map_one C, ← single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 2
  omega

private theorem support_endpoints_binomial_mul (V : K[T;T⁻¹]) {a b : ℤ}
    (ha : a ∈ V.coeff.support) (hb : b ∈ V.coeff.support)
    (hV : V.coeff.support ⊆ Finset.Icc a b) (m : ℕ) :
    let P := (1 + T 1) ^ m * V
    a ∈ P.coeff.support ∧ b + (m : ℤ) ∈ P.coeff.support ∧
      P.coeff.support ⊆ Finset.Icc a (b + (m : ℤ)) := by
  induction m with
  | zero => simpa only [pow_zero, one_mul, Nat.cast_zero, add_zero] using ⟨ha, hb, hV⟩
  | succ m ih =>
    let P : K[T;T⁻¹] := (1 + T 1) ^ m * V
    obtain ⟨hl, hr, hs⟩ := ih
    have coeff_zero (l : ℤ) (h : l < a ∨ b + (m : ℤ) < l) : P.coeff l = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hm
      have := Finset.mem_Icc.mp (hs hm)
      omega
    dsimp only
    rw [pow_succ', mul_assoc]
    simp only [Nat.cast_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, coeff_one_add_T_mul,
        coeff_zero (a - 1) (Or.inl (by omega)), add_zero]
      exact Finsupp.mem_support_iff.mp hl
    · rw [Finsupp.mem_support_iff, coeff_one_add_T_mul, coeff_zero _ (Or.inr (by omega)),
        zero_add, show b + ((m : ℤ) + 1) - 1 = b + m by omega]
      exact Finsupp.mem_support_iff.mp hr
    · intro l hl
      rw [Finsupp.mem_support_iff, coeff_one_add_T_mul] at hl
      apply Finset.mem_Icc.mpr
      by_contra! h
      exact hl (by rw [coeff_zero l (by omega), coeff_zero (l - 1) (by omega), add_zero])

private theorem factor_support_subset (V : K[T;T⁻¹]) (hV : V ≠ 0) (m : ℕ) {L R : ℤ}
    (hs : ((1 + T 1) ^ m * V).coeff.support ⊆ Finset.Icc L R) :
    V.coeff.support ⊆ Finset.Icc L (R - (m : ℤ)) := by
  have hn : V.coeff.support.Nonempty := by
    simpa only [Finsupp.support_nonempty_iff, ne_eq, AddMonoidAlgebra.coeff_eq_zero] using hV
  let a := V.coeff.support.min' hn
  let b := V.coeff.support.max' hn
  have hVab : V.coeff.support ⊆ Finset.Icc a b := fun l hl ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hl, Finset.le_max' _ _ hl⟩
  obtain ⟨ha, hb, _⟩ := support_endpoints_binomial_mul V
    (Finset.min'_mem _ _) (Finset.max'_mem _ _) hVab m
  have hL := (Finset.mem_Icc.mp (hs ha)).1
  have hR := (Finset.mem_Icc.mp (hs hb)).2
  intro l hl
  obtain ⟨hal, hlb⟩ := Finset.mem_Icc.mp (hVab hl)
  exact Finset.mem_Icc.mpr ⟨hL.trans hal, by omega⟩

/-- Divisibility by `(1 + T 1)^m` forces support width at least `m`. At equality, evaluation
at one determines the binomial filter and its cubic and quartic specializations.
`module: binomial-filter.shortest` -/
theorem eq_binomial_of_support_subset [NeZero (2 : K)] (m : ℕ) :
    let X : K[T;T⁻¹] := T 1
    (∀ (P : K[T;T⁻¹]) (L R : ℤ), P ≠ 0 → (1 + X) ^ m ∣ P →
      P.coeff.support ⊆ Finset.Icc L R → (m : ℤ) ≤ R - L) ∧
    (∀ (W : K[T;T⁻¹]) (l₀ : ℤ), (1 + X) ^ m ∣ W →
      W.coeff.support ⊆ Finset.Icc l₀ (l₀ + (m : ℤ)) →
      eval₂ (RingHom.id K) 1 W = 2 →
      W = C ((2 : K) ^ (1 - (m : ℤ))) * T l₀ * (1 + X) ^ m ∧
      (m = 3 → W = C ((4 : K)⁻¹) * T l₀ * (1 + X) ^ 3) ∧
      (m = 4 → W = C ((8 : K)⁻¹) * T l₀ * (1 + 4 * X + 6 * X ^ 2 + 4 * X ^ 3 + X ^ 4))) := by
  dsimp only
  constructor
  · rintro P L R hP ⟨V, rfl⟩ hs
    have hV : V ≠ 0 := by rintro rfl; simp at hP
    have hn : V.coeff.support.Nonempty := by
      simpa only [Finsupp.support_nonempty_iff, ne_eq, AddMonoidAlgebra.coeff_eq_zero] using hV
    obtain ⟨l, hl⟩ := hn
    obtain ⟨hL, hR⟩ := Finset.mem_Icc.mp (factor_support_subset V hV m hs hl)
    omega
  · rintro W l₀ ⟨V, rfl⟩ hs he
    have hV : V ≠ 0 := by
      rintro rfl
      exact NeZero.ne (2 : K) (by simpa using he.symm)
    have hmon : V = C (V.coeff l₀) * T l₀ := by
      rw [← single_eq_C_mul_T]
      ext l
      rw [AddMonoidAlgebra.coeff_single]
      by_cases hl : l = l₀
      · subst l
        simp
      · rw [Finsupp.single_eq_of_ne hl]
        apply Finsupp.notMem_support_iff.mp
        intro hmem
        obtain ⟨hL, hR⟩ := Finset.mem_Icc.mp (factor_support_subset V hV m hs hmem)
        omega
    have hc : V.coeff l₀ = (2 : K) ^ (1 - (m : ℤ)) := by
      conv at he => lhs; rw [hmon]
      simp only [map_mul, map_pow, map_add, map_one, eval₂_T, eval₂_C, one_zpow, Units.val_one,
        mul_one, RingHom.id_apply, one_add_one_eq_two] at he
      apply (mul_left_cancel₀ (pow_ne_zero m (NeZero.ne (2 : K))))
      rw [he, zpow_sub₀ (NeZero.ne (2 : K)), zpow_one, zpow_natCast]
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (NeZero.ne (2 : K)))]
    have hW : (1 + T 1) ^ m * V = C ((2 : K) ^ (1 - (m : ℤ))) * T l₀ * (1 + T 1) ^ m := by
      calc
        _ = V * (1 + T 1) ^ m := mul_comm _ _
        _ = _ := congrArg (· * (1 + T 1) ^ m) (hmon.trans (by rw [hc]))
    refine ⟨hW, ?_, ?_⟩
    · rintro rfl
      rw [hW, show (1 - ((3 : ℕ) : ℤ)) = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat,
        show (2 : K) ^ (2 : ℕ) = 4 by ring]
    · rintro rfl
      rw [hW, show (1 - ((4 : ℕ) : ℤ)) = -(3 : ℤ) by decide, zpow_neg, zpow_ofNat,
        show (2 : K) ^ (3 : ℕ) = 8 by ring]
      ring

end CftAnyons.LaurentPolynomial
