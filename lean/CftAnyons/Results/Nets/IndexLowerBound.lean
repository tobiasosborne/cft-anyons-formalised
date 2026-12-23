/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Orthogonal unitaries bound the constant of an expectation -/

@[expose] public section

namespace CftAnyons

/-- A normal conditional expectation of `M` preserves finite sums of elements of `M`. -/
private theorem IsNormalExpectation.map_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {κ : Type*} (t : Finset κ)
    (x : κ → H →L[ℂ] H) (hx : ∀ k ∈ t, x k ∈ M) : E (∑ k ∈ t, x k) = ∑ k ∈ t, E (x k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hE.of_mem 0 (zero_mem N)
  | insert k t hk ih =>
    have ht : ∀ j ∈ t, x j ∈ M := fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      hE.map_add _ (hx k (Finset.mem_insert_self k t)) _ (sum_mem ht), ih ht]

/-- Let `E` be a normal conditional expectation of `M` onto `N` with `c x ≤ E x` for `x ≥ 0`. If `M`
contains `n` unitaries `u i` with `E (u i* u j) = 0` for `i ≠ j`, and `N` contains `n` isometries
with orthogonal ranges, then `n c ≤ 1`. `module: index-lower-bound.main` -/
theorem IsNormalExpectation.card_mul_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {c : ℝ}
    (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) {ι : Type*} [Fintype ι] {u s : ι → H →L[ℂ] H}
    (hu : ∀ i, u i ∈ M) (huu : ∀ i, u i ∈ unitary (H →L[ℂ] H))
    (hE₀ : ∀ i j, i ≠ j → E (star (u i) * u j) = 0) (hs : ∀ i, s i ∈ N)
    (hss : ∀ i, star (s i) * s i = 1) (hss' : ∀ i j, i ≠ j → star (s i) * s j = 0) :
    Fintype.card ι * c ≤ 1 := by
  classical
  set X := ∑ i, u i * star (s i)
  set p := ∑ i, s i * star (s i)
  have hXM : star X * X ∈ M :=
    have h : X ∈ M := sum_mem fun i _ ↦ mul_mem (hu i) (star_mem (hE.le (hs i)))
    mul_mem (star_mem h) h
  have hXX : X * star X = (Fintype.card ι : ℝ) • 1 := by
    have (i j : ι) : u i * star (s i) * (s j * star (u j)) = if i = j then 1 else 0 := by
      rw [mul_assoc, ← mul_assoc (star (s i))]
      split_ifs with h
      · rw [← h, hss, one_mul, Unitary.mul_star_self_of_mem (huu i)]
      · rw [hss' i j h, zero_mul, mul_zero]
    simp [X, star_sum, Finset.sum_mul_sum, this, Nat.cast_smul_eq_nsmul]
  -- the expectation keeps only the diagonal terms of `X* X`
  have hEX : E (star X * X) = p := by
    have hx (i j : ι) : star (u i) * u j ∈ M := mul_mem (star_mem (hu i)) (hu j)
    have hterm (i j : ι) : E (s i * (star (u i) * u j) * star (s j)) =
        if i = j then s i * star (s i) else 0 := by
      rw [hE.bimodule _ (hs i) _ (hx i j) _ (star_mem (hs j))]
      split_ifs with h
      · rw [← h, Unitary.star_mul_self_of_mem (huu i), hE.of_mem 1 (one_mem N), mul_one]
      · rw [hE₀ i j h, mul_zero, zero_mul]
    have hsum : star X * X = ∑ q : ι × ι, s q.1 * (star (u q.1) * u q.2) * star (s q.2) := by
      simp [X, star_sum, Finset.sum_mul_sum, Fintype.sum_prod_type, mul_assoc]
    rw [hsum, hE.map_sum _ _ fun q _ ↦
      mul_mem (mul_mem (hE.le (hs _)) (hx _ _)) (star_mem (hE.le (hs _)))]
    simp [hterm, Fintype.sum_prod_type, p]
  -- `p` is a projection
  have hp : p ≤ 1 := by
    have (i j : ι) : s i * star (s i) * (s j * star (s j)) =
        if i = j then s i * star (s i) else 0 := by
      rw [mul_assoc, ← mul_assoc (star (s i))]
      split_ifs with h
      · rw [← h, hss, one_mul]
      · rw [hss' i j h, zero_mul, mul_zero]
    have hproj : IsStarProjection p :=
      ⟨by simp [IsIdempotentElem, p, Finset.sum_mul_sum, this], by
        simp [isSelfAdjoint_iff, p, star_sum]⟩
    exact hproj.le_one
  -- conjugate `c X* X ≤ 1` by `X`
  have h : c • (star X * X) ≤ 1 := ((hb _ hXM (star_mul_self_nonneg X)).trans_eq hEX).trans hp
  have h' : algebraMap ℝ (H →L[ℂ] H) (c * (Fintype.card ι * Fintype.card ι)) ≤
      algebraMap ℝ (H →L[ℂ] H) (Fintype.card ι) := by
    convert star_right_conjugate_le_conjugate h X using 1
    · rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc X, hXX, mul_assoc, hXX]
      simp [Algebra.algebraMap_eq_smul_one, smul_smul]
    · rw [mul_one, hXX, Algebra.algebraMap_eq_smul_one]
  have h'' := algebraMap_le_algebraMap.1 h'
  rcases (Fintype.card ι).eq_zero_or_pos with h₀ | h₀
  · simp [h₀]
  · have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h₀
    exact le_of_mul_le_mul_right (by linarith) this

end CftAnyons
