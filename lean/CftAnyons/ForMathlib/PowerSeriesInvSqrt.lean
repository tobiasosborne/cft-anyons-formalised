/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.PowerSeriesAbsNorm
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Complex.Basic

/-!
# The inverse square root of a power series with noncommuting coefficients

Let `M` be a power series over a complex normed star algebra with constant coefficient `1` and
self-adjoint coefficients. Then some series `N` with constant coefficient `1` and self-adjoint
coefficients solves `N * M * N = 1`. Its coefficient of order `i` is a polynomial in the
coefficients of `M` of order at most `i`. If the weighted norm of `M - 1` is at most `1 / 3`, then
that of `N - 1` is at most `1 / 2`.

The series `N` is the fixed point of a map for which the coefficients of order at most `n + 1` of
the value depend only on the coefficients of order at most `n` of the argument.
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R]

/-- The orders of vanishing of two series add up in the product. -/
theorem coeff_mul_eq_zero_of_lt_add {f g : R⟦X⟧} {a b : ℕ} (hf : ∀ i < a, coeff i f = 0)
    (hg : ∀ i < b, coeff i g = 0) : ∀ i < a + b, coeff i (f * g) = 0 := by
  intro i hi
  rw [coeff_mul]
  refine sum_eq_zero fun p hp ↦ ?_
  have := mem_antidiagonal.mp hp
  rcases lt_or_ge p.1 a with h | h
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]

/-- If the coefficients of `Φ Y` of order at most `n + 1` depend only on those of `Y` of order at
most `n`, for series `Y` without constant term, then `Φ` has a fixed point. Its coefficients are
those of the iterates of `Φ`. -/
theorem exists_fixedPoint_of_coeff_eq (Φ : R⟦X⟧ → R⟦X⟧)
    (h0 : ∀ Y, coeff 0 Y = 0 → coeff 0 (Φ Y) = 0)
    (h : ∀ n Y Z, coeff 0 Y = 0 → coeff 0 Z = 0 → (∀ i ≤ n, coeff i Y = coeff i Z) →
      ∀ i ≤ n + 1, coeff i (Φ Y) = coeff i (Φ Z)) :
    ∃ Y, coeff 0 Y = 0 ∧ Φ Y = Y ∧ ∀ n, ∀ i ≤ n, coeff i Y = coeff i (Φ^[n] 0) := by
  have hz (n : ℕ) : coeff 0 (Φ^[n] 0) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply']; exact h0 _ ih
  have hstep (n : ℕ) : ∀ i ≤ n, coeff i (Φ^[n + 1] 0) = coeff i (Φ^[n] 0) := by
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [hz, hz]
    | succ n ih =>
      intro i hi
      rw [Function.iterate_succ_apply' Φ (n + 1)]
      exact (h n _ _ (hz _) (hz _) ih i hi).trans (by rw [Function.iterate_succ_apply'])
  have hst (i k : ℕ) : coeff i (Φ^[i + k] 0) = coeff i (Φ^[i] 0) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih, ← add_assoc]; exact hstep (i + k) i (by omega)
  have key (n i : ℕ) (hi : i ≤ n) :
      coeff i (mk fun i ↦ coeff i (Φ^[i] 0)) = coeff i (Φ^[n] 0) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [coeff_mk, hst]
  have hY0 : coeff 0 (mk fun i ↦ coeff i (Φ^[i] 0)) = 0 := by rw [key 0 0 le_rfl, hz]
  refine ⟨mk fun i ↦ coeff i (Φ^[i] 0), hY0, ?_, key⟩
  ext i
  rw [h i _ _ hY0 (hz i) (key i) i (by omega), ← Function.iterate_succ_apply' Φ i,
    key (i + 1) i (by omega)]

end Semiring

/-- If the coefficients of two series below order `n` lie in a subalgebra, so do those of the
product. -/
theorem coeff_mul_mem {𝕜 R : Type*} [CommSemiring 𝕜] [Semiring R] [Algebra 𝕜 R]
    (S : Subalgebra 𝕜 R) {f g : R⟦X⟧} {n : ℕ} (hf : ∀ i < n, coeff i f ∈ S)
    (hg : ∀ i < n, coeff i g ∈ S) : ∀ i < n, coeff i (f * g) ∈ S := by
  intro i hi
  rw [coeff_mul]
  refine S.sum_mem fun p hp ↦ ?_
  have := mem_antidiagonal.mp hp
  exact S.mul_mem (hf _ (by omega)) (hg _ (by omega))

/-- The coefficientwise adjoint reverses products. -/
theorem star_coeff_mul {R : Type*} [Semiring R] [StarRing R] {f g f' g' : R⟦X⟧}
    (hf : ∀ i, star (coeff i f) = coeff i f') (hg : ∀ i, star (coeff i g) = coeff i g') (n : ℕ) :
    star (coeff n (f * g)) = coeff n (g' * f') := by
  rw [coeff_mul, coeff_mul, star_sum, ← Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun p _ ↦ by rw [star_mul, hf, hg]; rfl

variable {R : Type*} [NormedRing R]

/-- The weighted norm is homogeneous. -/
theorem absNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] (r : ℝ≥0) (c : 𝕜)
    (f : R⟦X⟧) : absNorm r (c • f) = ‖c‖ₑ * absNorm r f := by
  rw [absNorm, absNorm, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i ↦ by rw [coeff_smul, eNorm_smul, mul_assoc]

/-- A bound on the weighted norms of series passes to a series whose coefficients up to any order
are those of one of them. -/
theorem absNorm_le_of_coeff_eq {r : ℝ≥0} {C : ℝ≥0∞} {f : R⟦X⟧} {F : ℕ → R⟦X⟧}
    (h : ∀ n, ∀ i ≤ n, coeff i f = coeff i (F n)) (hF : ∀ n, absNorm r (F n) ≤ C) :
    absNorm r f ≤ C := by
  rw [absNorm, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n ↦ le_trans ?_ (hF n)
  rw [sum_congr rfl fun i hi ↦ by rw [h n i (mem_range.mp hi).le]]
  exact sum_le_tsum _

variable [StarRing R] [NormedAlgebra ℂ R] [StarModule ℂ R]

/-- **Inverse square root of a power series.** Let `M` have constant coefficient `1`, self-adjoint
coefficients and weighted norm of `M - 1` at most `1 / 3`. Then `N * M * N = 1` for a series `N`
with constant coefficient `1`, self-adjoint coefficients and weighted norm of `N - 1` at most
`1 / 2`. If the coefficients of `M` below order `n` lie in a subalgebra, so do those of `N`. -/
theorem exists_mul_mul_eq_one {M : R⟦X⟧} {r : ℝ≥0} (h1 : ‖(1 : R)‖ ≤ 1) (hM0 : coeff 0 M = 1)
    (hMs : ∀ i, IsSelfAdjoint (coeff i M)) (hM : absNorm r (M - 1) ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞)) :
    ∃ N : R⟦X⟧, N * M * N = 1 ∧ coeff 0 N = 1 ∧ (∀ i, IsSelfAdjoint (coeff i N)) ∧
      absNorm r (N - 1) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      ∀ (S : Subalgebra ℂ R) (n : ℕ), (∀ i < n, coeff i M ∈ S) → ∀ i < n, coeff i N ∈ S := by
  let L := M - 1
  let Φ : R⟦X⟧ → R⟦X⟧ := fun Y ↦ (-(1 / 2) : ℂ) • (L + Y * L + L * Y + Y * M * Y)
  have hL0 : ∀ i < 1, coeff i L = 0 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [map_sub, hM0, coeff_zero_one, sub_self]
  have hLs (i : ℕ) : star (coeff i L) = coeff i L := by
    have : IsSelfAdjoint (coeff i (1 : R⟦X⟧)) := by
      rw [coeff_one]
      split_ifs
      exacts [.one R, .zero R]
    rw [map_sub]
    exact (hMs i).sub this
  have one_lt {Y : R⟦X⟧} (hY : coeff 0 Y = 0) : ∀ i < 1, coeff i Y = 0 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact hY
  obtain ⟨Y, hY0, hY, hYi⟩ := exists_fixedPoint_of_coeff_eq Φ (fun Y hY ↦ by
      have h1 := coeff_mul_eq_zero_of_lt_add (one_lt hY) hL0 0 (by omega)
      have h2 := coeff_mul_eq_zero_of_lt_add hL0 (one_lt hY) 0 (by omega)
      have h3 := coeff_mul_eq_zero_of_lt_add (a := 0) (f := Y * M) (by simp) (one_lt hY) 0
        (by omega)
      simp only [Φ, coeff_smul, map_add, hL0 0 one_pos, h1, h2, h3, add_zero, smul_zero])
    (fun n Y Z hY hZ h i hi ↦ by
      have hd : ∀ i < n + 1, coeff i (Y - Z) = 0 := fun i hi ↦ by
        rw [map_sub, h i (by omega), sub_self]
      have e : Φ Y - Φ Z = (-(1 / 2) : ℂ) •
          ((Y - Z) * L + L * (Y - Z) + (Y - Z) * M * Y + Z * M * (Y - Z)) := by
        simp only [Φ]
        rw [← smul_sub]
        congr 1
        noncomm_ring
      have h1 := coeff_mul_eq_zero_of_lt_add hd hL0 i (by omega)
      have h2 := coeff_mul_eq_zero_of_lt_add hL0 hd i (by omega)
      have h3 := coeff_mul_eq_zero_of_lt_add
        (coeff_mul_eq_zero_of_lt_add (b := 0) hd (g := M) (by simp)) (one_lt hY) i (by omega)
      have h4 := coeff_mul_eq_zero_of_lt_add
        (coeff_mul_eq_zero_of_lt_add (b := 0) (one_lt hZ) (g := M) (by simp)) hd i (by omega)
      rw [← sub_eq_zero, ← map_sub, e, coeff_smul, map_add, map_add, map_add, h1, h2, h3, h4]
      simp)
  have hstar (n : ℕ) : ∀ i, star (coeff i (Φ^[n] 0)) = coeff i (Φ^[n] 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      have h3 := star_coeff_mul (star_coeff_mul ih fun i ↦ (hMs i).star_eq) ih i
      rw [← mul_assoc] at h3
      simp only [Φ, coeff_smul, map_add, star_smul, star_add, hLs, star_coeff_mul ih hLs,
        star_coeff_mul hLs ih, h3]
      congr 1
      · simp
      · abel
  have hmem (S : Subalgebra ℂ R) (m : ℕ) (hS : ∀ i < m, coeff i M ∈ S) (n : ℕ) :
      ∀ i < m, coeff i (Φ^[n] 0) ∈ S := by
    have hSL : ∀ i < m, coeff i L ∈ S := fun i hi ↦ by
      rw [map_sub, coeff_one]
      split_ifs
      exacts [S.sub_mem (hS i hi) S.one_mem, S.sub_mem (hS i hi) S.zero_mem]
    induction n with
    | zero => simp [S.zero_mem]
    | succ n ih =>
      intro i hi
      rw [Function.iterate_succ_apply']
      simp only [Φ, coeff_smul, map_add]
      exact S.smul_mem (S.add_mem (S.add_mem (S.add_mem (hSL i hi) (coeff_mul_mem S ih hSL i hi))
        (coeff_mul_mem S hSL ih i hi)) (coeff_mul_mem S (coeff_mul_mem S ih hS) ih i hi)) _
  have hM' : absNorm r M ≤ ((4 / 3 : ℝ≥0) : ℝ≥0∞) := by
    calc absNorm r M = absNorm r (1 + (M - 1)) := by rw [add_sub_cancel]
      _ ≤ 1 + ((1 / 3 : ℝ≥0) : ℝ≥0∞) :=
        (absNorm_add_le r _ _).trans (add_le_add (absNorm_one_le r h1) hM)
      _ = ((4 / 3 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_one, ← ENNReal.coe_add]
        norm_num
  have hnorm (n : ℕ) : absNorm r (Φ^[n] 0) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    induction n with
    | zero => simp [absNorm]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set Z := Φ^[n] 0
      have h2 : ‖(-(1 / 2) : ℂ)‖ₑ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [eNorm_eq_nnNorm, ENNReal.coe_inj]
        ext
        simp
      calc absNorm r (Φ Z)
          = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * absNorm r (L + Z * L + L * Z + Z * M * Z) := by
            rw [absNorm_smul, h2]
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (absNorm r L + absNorm r Z * absNorm r L +
            absNorm r L * absNorm r Z + absNorm r Z * absNorm r M * absNorm r Z) := by
          gcongr
          refine (absNorm_add_le r _ _).trans (add_le_add ((absNorm_add_le r _ _).trans (add_le_add
            ((absNorm_add_le r _ _).trans (add_le_add le_rfl (absNorm_mul_le r _ _)))
            (absNorm_mul_le r _ _))) ((absNorm_mul_le r _ _).trans ?_))
          gcongr
          exact absNorm_mul_le r _ _
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (((1 / 3 : ℝ≥0) : ℝ≥0∞) +
            ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((1 / 3 : ℝ≥0) : ℝ≥0∞) +
            ((1 / 3 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) +
            ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((4 / 3 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞)) := by
          gcongr
        _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
          simp only [← ENNReal.coe_mul, ← ENNReal.coe_add]
          norm_num
  refine ⟨1 + Y, ?_, by rw [map_add, coeff_zero_one, hY0, add_zero], fun i ↦ ?_, ?_,
    fun S n hS i hi ↦ ?_⟩
  · have h2 : (2 : ℂ) • Y = -(L + Y * L + L * Y + Y * M * Y) := by
      conv_lhs => rw [← hY]
      rw [smul_smul, show (2 : ℂ) * -(1 / 2) = -1 by norm_num, neg_one_smul]
    calc (1 + Y) * M * (1 + Y) = 1 + ((2 : ℂ) • Y + (L + Y * L + L * Y + Y * M * Y)) := by
          rw [two_smul]
          simp only [L]
          noncomm_ring
      _ = 1 := by rw [h2, neg_add_cancel, add_zero]
  · rw [map_add]
    refine .add ?_ ((hYi i i le_rfl) ▸ hstar i i)
    rw [coeff_one]
    split_ifs
    exacts [.one R, .zero R]
  · rw [add_sub_cancel_left]
    exact absNorm_le_of_coeff_eq hYi hnorm
  · rw [map_add, coeff_one, hYi i i le_rfl]
    refine S.add_mem ?_ (hmem S n hS i i hi)
    split_ifs
    exacts [S.one_mem, S.zero_mem]

end PowerSeries
