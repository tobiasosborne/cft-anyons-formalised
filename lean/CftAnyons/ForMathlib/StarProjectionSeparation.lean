/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.Order.Chebyshev

/-!
# Separation of the ranges of projections

Two estimates for vectors in the ranges of projections on a Hilbert space. If the products of any
two of finitely many projections are small, their ranges are independent, with a bound. If a
positive operator is large on the range of a projection `p` and small at a vector `ξ`, then `ξ` is
far from `p ξ`.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsStarProjection

/-- A projection can be moved to the other side of an inner product. -/
theorem inner_apply_left {p : H →L[ℂ] H} (hp : IsStarProjection p) (ξ η : H) :
    ⟪p ξ, η⟫_ℂ = ⟪ξ, p η⟫_ℂ := by
  conv_lhs => rw [← hp.isSelfAdjoint.star_eq, star_eq_adjoint, adjoint_inner_left]

/-- Applying a projection twice is applying it once. -/
theorem apply_apply {p : H →L[ℂ] H} (hp : IsStarProjection p) (ξ : H) : p (p ξ) = p ξ :=
  congr($hp.isIdempotentElem.eq ξ)

/-- Pythagoras for a projection. -/
theorem norm_sq_add_norm_sub_sq {p : H →L[ℂ] H} (hp : IsStarProjection p) (ξ : H) :
    ‖p ξ‖ ^ 2 + ‖ξ - p ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
  have h : ⟪p ξ, ξ - p ξ⟫_ℂ = 0 := by
    rw [hp.inner_apply_left, map_sub, hp.apply_apply, sub_self, inner_zero_right]
  have := norm_add_sq (𝕜 := ℂ) (p ξ) (ξ - p ξ)
  rw [h, map_zero, mul_zero, add_zero, add_sub_cancel] at this
  exact this.symm

/-- If the products of any two of finitely many projections have norm at most `ε`, then vectors in
their ranges are almost orthogonal. For `card ι * ε < 1` the ranges are independent. -/
theorem one_sub_mul_sum_norm_sq_le {ι : Type*} [Fintype ι] {p : ι → H →L[ℂ] H}
    (hp : ∀ i, IsStarProjection (p i)) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i j, i ≠ j → ‖p i * p j‖ ≤ ε)
    {ζ : ι → H} (hζ : ∀ i, p i (ζ i) = ζ i) :
    (1 - Fintype.card ι * ε) * ∑ i, ‖ζ i‖ ^ 2 ≤ ‖∑ i, ζ i‖ ^ 2 := by
  classical
  have key (i j : ι) : (if i = j then ‖ζ i‖ ^ 2 else 0) - ε * (‖ζ i‖ * ‖ζ j‖) ≤
      RCLike.re ⟪ζ i, ζ j⟫_ℂ := by
    split_ifs with hij
    · subst hij
      rw [inner_self_eq_norm_sq]
      exact sub_le_self _ (by positivity)
    · have h₁ : ⟪ζ i, ζ j⟫_ℂ = ⟪ζ i, (p i * p j) (ζ j)⟫_ℂ := by
        rw [mul_apply_eq_comp, ← (hp i).inner_apply_left, hζ, hζ]
      have h₂ : ‖⟪ζ i, ζ j⟫_ℂ‖ ≤ ε * (‖ζ i‖ * ‖ζ j‖) := by
        rw [h₁]
        calc _ ≤ ‖ζ i‖ * ‖(p i * p j) (ζ j)‖ := norm_inner_le_norm _ _
          _ ≤ ‖ζ i‖ * (ε * ‖ζ j‖) := by
            gcongr
            exact (p i * p j).le_of_opNorm_le (h i j hij) _
          _ = _ := by ring
      rw [zero_sub]
      exact (neg_le_neg h₂).trans (neg_le_of_abs_le (RCLike.abs_re_le_norm _))
  have h₁ : ‖∑ i, ζ i‖ ^ 2 = ∑ i, ∑ j, RCLike.re ⟪ζ i, ζ j⟫_ℂ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_sum, map_sum]
  have h₂ : ∑ i, ∑ j, ((if i = j then ‖ζ i‖ ^ 2 else 0) - ε * (‖ζ i‖ * ‖ζ j‖)) =
      ∑ i, ‖ζ i‖ ^ 2 - ε * (∑ i, ‖ζ i‖) ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, sq (∑ i, ‖ζ i‖), ← Finset.sum_mul]
  have h₃ : (∑ i, ‖ζ i‖) ^ 2 ≤ Fintype.card ι * ∑ i, ‖ζ i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have h₄ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ key i j
  rw [h₂, ← h₁] at h₄
  nlinarith [mul_le_mul_of_nonneg_left h₃ hε]

section family

variable {ι : Type*} [Fintype ι] {p : ι → H →L[ℂ] H}

/-- The quadratic form of a sum of projections. -/
theorem sum_norm_sq_eq (hp : ∀ i, IsStarProjection (p i)) (ξ : H) :
    ∑ i, ‖p i ξ‖ ^ 2 = (∑ i, p i).reApplyInnerSelf ξ := by
  rw [reApplyInnerSelf_apply, sum_apply, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), (hp i).inner_apply_left, (hp i).apply_apply,
    ← (hp i).inner_apply_left]

/-- The sum `q` of finitely many almost orthogonal projections satisfies `c • q ≤ q * q`. -/
theorem smul_sum_le_sum_mul_sum (hp : ∀ i, IsStarProjection (p i)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j, i ≠ j → ‖p i * p j‖ ≤ ε) :
    (1 - Fintype.card ι * ε) • ∑ i, p i ≤ (∑ i, p i) * ∑ i, p i := by
  set c := 1 - Fintype.card ι * ε
  have hq : IsSelfAdjoint (∑ i, p i) := isSelfAdjoint_sum _ fun i _ ↦ (hp i).isSelfAdjoint
  rw [le_def, isPositive_def']
  refine ⟨((hq.commute_iff hq).1 (.refl _)).sub (.smul (.all c) hq), fun ξ ↦ ?_⟩
  have h₁ := one_sub_mul_sum_norm_sq_le hp hε h fun i ↦ (hp i).apply_apply ξ
  rw [sum_norm_sq_eq hp, ← sum_apply] at h₁
  have h₂ : ((∑ i, p i) * ∑ i, p i).reApplyInnerSelf ξ = ‖(∑ i, p i) ξ‖ ^ 2 := by
    rw [reApplyInnerSelf_apply, mul_apply_eq_comp, ← adjoint_inner_right, ← star_eq_adjoint,
      hq.star_eq, inner_self_eq_norm_sq]
  have h₃ : (c • ∑ i, p i).reApplyInnerSelf ξ = c * (∑ i, p i).reApplyInnerSelf ξ := by
    rw [reApplyInnerSelf_apply, smul_apply, ← Complex.coe_smul, inner_smul_left,
      Complex.conj_ofReal]
    exact Complex.re_ofReal_mul _ _
  rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, ← reApplyInnerSelf_apply,
    ← reApplyInnerSelf_apply, h₂, h₃]
  exact sub_nonneg.2 h₁

/-- Let `q` be the sum of finitely many almost orthogonal projections `p i`, and `x` self-adjoint
with `q * x * q = q`. Then `p j * x * p i` is `p i` for `j = i` and vanishes otherwise. -/
theorem mul_mul_eq_ite [DecidableEq ι] (hp : ∀ i, IsStarProjection (p i)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j, i ≠ j → ‖p i * p j‖ ≤ ε) (hι : Fintype.card ι * ε < 1) {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hqx : (∑ i, p i) * x * ∑ i, p i = ∑ i, p i) (j i : ι) :
    p j * x * p i = if j = i then p i else 0 := by
  set q := ∑ i, p i with hqdef
  have hq : IsSelfAdjoint q := isSelfAdjoint_sum _ fun i _ ↦ (hp i).isSelfAdjoint
  -- `q * x` is the identity on the range of each `p i`
  have h₁ : q * x * p i = p i := by
    have h₁ : q * (1 - x * q) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hqx, sub_self]
    have h₂ : p i * (1 - x * q) = 0 := by
      ext ξ
      have h := sum_norm_sq_eq hp ((1 - x * q) ξ)
      rw [← hqdef, reApplyInnerSelf_apply, ← mul_apply_eq_comp q, h₁, zero_apply, inner_zero_left,
        map_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at h
      simpa using h i (Finset.mem_univ i)
    have h₃ := congr(star $h₂)
    rw [star_mul, star_sub, star_mul, star_one, star_zero, hx.star_eq, hq.star_eq,
      (hp i).isSelfAdjoint.star_eq, sub_mul, one_mul, sub_eq_zero] at h₃
    exact h₃.symm
  ext ξ
  let ζ (j : ι) : H := p j (x (p i ξ)) - if j = i then p i ξ else 0
  have hζ (j : ι) : p j (ζ j) = ζ j := by
    simp only [ζ, map_sub, (hp j).apply_apply]
    split_ifs with h
    · rw [h, (hp i).apply_apply]
    · rw [map_zero]
  have hζ₀ : ∑ j, ζ j = 0 := by
    rw [Finset.sum_sub_distrib, ← sum_apply, Finset.sum_ite_eq' Finset.univ i,
      ite_eq_left (Finset.mem_univ _), sub_eq_zero]
    exact congr($h₁ ξ)
  have h₂ := one_sub_mul_sum_norm_sq_le hp hε h hζ
  rw [hζ₀, norm_zero, zero_pow two_ne_zero] at h₂
  have h₃ : ∑ j, ‖ζ j‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h₂ (sub_pos.2 hι))
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at h₃
  have h₄ : ζ j = 0 := by simpa using h₃ j (Finset.mem_univ j)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, sub_eq_zero.1 h₄]
  split_ifs <;> rfl

end family

/-- If a positive operator `c` is at most `r` at `ξ` and at least `s > r` at `p ξ`, then `ξ` is far
from its projection `p ξ`. -/
theorem mul_norm_le_norm_sub {p c : H →L[ℂ] H} (hp : IsStarProjection p) (hc : 0 ≤ c) {r s : ℝ}
    (hs : 0 ≤ s) {ξ : H} (h₁ : c.reApplyInnerSelf ξ ≤ r * ‖ξ‖ ^ 2)
    (h₂ : s * ‖p ξ‖ ^ 2 ≤ c.reApplyInnerSelf (p ξ)) :
    (s - r) * ‖ξ‖ ≤ (s + 2 * ‖c‖) * ‖ξ - p ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hpyth := hp.norm_sq_add_norm_sub_sq ξ
  set η := p ξ
  set ρ := ξ - η with hρ
  have hξηρ : ξ = η + ρ := by simp [hρ]
  have hηξ : ‖η‖ ≤ ‖ξ‖ := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖ρ‖]) (norm_nonneg _) |>.2
  have hρξ : ‖ρ‖ ≤ ‖ξ‖ := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖η‖]) (norm_nonneg _) |>.2
  have hb (x y : H) : -(‖c‖ * (‖x‖ * ‖y‖)) ≤ RCLike.re ⟪c x, y⟫_ℂ := by
    refine neg_le_of_abs_le ((RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
    rw [← mul_assoc]
    gcongr
    exact c.le_opNorm x
  have hexp : c.reApplyInnerSelf ξ = c.reApplyInnerSelf η + RCLike.re ⟪c η, ρ⟫_ℂ +
      RCLike.re ⟪c ρ, η⟫_ℂ + c.reApplyInnerSelf ρ := by
    conv_lhs => rw [hξηρ]
    simp only [reApplyInnerSelf_apply, map_add, inner_add_left, inner_add_right]
    ring
  have hρ₀ : 0 ≤ c.reApplyInnerSelf ρ := (nonneg_iff_isPositive.1 hc).re_inner_nonneg_left ρ
  have h₃ := hb η ρ
  have h₄ := hb ρ η
  have h₅ : ‖c‖ * (‖η‖ * ‖ρ‖) ≤ ‖c‖ * (‖ξ‖ * ‖ρ‖) := by gcongr
  have h₆ : s * ‖ρ‖ ^ 2 ≤ s * (‖ξ‖ * ‖ρ‖) := by rw [sq]; gcongr
  have h₇ : (s - r) * ‖ξ‖ * ‖ξ‖ ≤ (s + 2 * ‖c‖) * ‖ρ‖ * ‖ξ‖ := by nlinarith
  exact le_of_mul_le_mul_right h₇ (norm_pos_iff.2 hξ)

end IsStarProjection
