/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleCuts
public import CftAnyons.Defs.CutLaw
public import CftAnyons.Defs.CutLetters
public import CftAnyons.Defs.LabelSpread
public import CftAnyons.Defs.PairWindow
import CftAnyons.Results.Nets.GridCutLaw
import CftAnyons.Results.Nets.SpreadIsometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The creation rule of the refinement circuit

A new cut is created near the middle between two neighbouring cuts. If the second cut is at most
one coarse bin further than the first, all three lie in the pair window of the bin of the first.
Where the law of the cuts does not vanish, the child places of neighbouring cuts have such a
distance, and it is large compared with the jitter of the new cut. -/

@[expose] public section

namespace CftAnyons

/-! ### Places on the circle -/

/-- The point of a place is its number divided by the number of all places. -/
private theorem gridPoint_eq_coe {m g : ℕ} [NeZero m] (p : ZMod m × Fin g) :
    gridPoint p = (((p.1.val * g + p.2.val) / (m * g) : ℝ) : UnitAddCircle) := by
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt p.2.isLt)
  rw [gridPoint, ZMod.toAddCircle_apply, ← AddCircle.coe_add, add_div, mul_div_mul_right _ _ hg]

/-- Two numbers with the same point of the circle differ by an integer. -/
private theorem exists_int_of_coe_eq {a b : ℝ} (h : (a : UnitAddCircle) = b) :
    ∃ β : ℤ, a = b + β := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨β, hβ⟩ := h
  exact ⟨β, by rw [zsmul_one] at hβ; linarith⟩

/-- A place at most two bins further than `p` lies in the pair window of the bin of `p`. -/
private theorem inPairWindow_of_gridPoint_eq_add {m n g : ℕ} [NeZero m] [NeZero n] (hm : m = 2 * n)
    {p y : ZMod m × Fin g} {u : ℝ} (hu₀ : 0 ≤ u) (hu : u ≤ 1 / n)
    (h : gridPoint y = gridPoint p + (u : UnitAddCircle)) : InPairWindow p.1 y.1 := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos p.2)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hmR : (m : ℝ) = 2 * n := mod_cast hm
  rw [gridPoint_eq_coe, gridPoint_eq_coe, ← AddCircle.coe_add] at h
  obtain ⟨β, hβ⟩ := exists_int_of_coe_eq h
  have hT : u * (m * g) = y.1.val * g + y.2.val - (p.1.val * g + p.2.val) - β * (m * g) := by
    rw [hmR] at hβ ⊢
    field_simp at hβ
    linarith
  have hT₁ : u * (m * g) ≤ 2 * g :=
    (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by rw [hmR]; field_simp)
  have hT₀ : 0 ≤ u * (m * g) := by positivity
  rw [hT] at hT₀ hT₁
  have h₀ : (0 : ℤ) ≤ y.1.val * g + y.2.val - (p.1.val * g + p.2.val) - β * (m * g) := mod_cast hT₀
  have h₁ : (y.1.val * g + y.2.val - (p.1.val * g + p.2.val) - β * (m * g) : ℤ) ≤ 2 * g :=
    mod_cast hT₁
  -- the bin of `y` is `R` bins after the start of the window, up to `β` turns
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = 2 * (p.1.val / 2) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = y.1.val - β * m - a := ⟨_, rfl⟩
  have ho := p.2.isLt
  have ho' := y.2.isLt
  have hj : ((p.1.val : ℕ) : ℤ) = a + (p.1.val % 2 : ℕ) := by omega
  have hr : ((p.1.val % 2 : ℕ) : ℤ) ≤ 1 := by omega
  have hr₀ : (0 : ℤ) ≤ (p.1.val % 2 : ℕ) := by omega
  generalize ((p.1.val % 2 : ℕ) : ℤ) = r at hj hr hr₀
  have hX : R * g + y.2.val = (y.1.val * g + y.2.val - (p.1.val * g + p.2.val) - β * (m * g)) +
      r * g + p.2.val := by
    rw [hR]; linear_combination (g : ℤ) * hj
  have hgZ : (0 : ℤ) < g := mod_cast Fin.pos p.2
  have hR₀ : 0 ≤ R := by
    by_contra hneg
    nlinarith [mul_nonneg hr₀ hgZ.le]
  have hR₄ : R < 4 := by
    by_contra hge
    nlinarith
  lift R to ℕ using hR₀
  refine mem_cyclicArc.2 ⟨R, by omega, ?_⟩
  have := congrArg (Int.cast (R := ZMod m)) hR
  push_cast [ZMod.natCast_self, ZMod.natCast_zmod_val] at this
  rw [← ha, this]
  ring

/-- Half a turn or less is the distance on the circle. -/
private theorem norm_coe_eq_self {t : ℝ} (h₀ : 0 ≤ t) (h : t ≤ 1 / 2) :
    ‖(t : UnitAddCircle)‖ = t := by
  rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by rwa [abs_of_nonneg h₀, abs_one]),
    abs_of_nonneg h₀]

/-! ### The creation rule -/

/-- Two places are related if the second one is between `3 / (4 q 2 ^ k)` and `1 / n` turns further
than the first. On a ring of `m = 2 n` bins with `g'` places each, the square roots of the hats
around the middle of two related places, divided by `√(m g')`, are a creation rule. This is the step
⟨1⟩2 of `module: cut-refinement.exists`. -/
theorem isCreationRule_hatAmplitude {m n g' q : ℕ} [NeZero m] [NeZero n] (hq : 0 < q) (hn : Even n)
    (hm : m = 2 * n) (hg' : 0 < g') (k : ℕ) (hL : 64 * q * 4 ^ (k + 1) ∣ m * g') :
    IsCreationRule
      (fun p p' : ZMod m × Fin g' ↦ ∃ t : ℝ, 3 / (4 * q * 2 ^ k) ≤ t ∧ t ≤ 1 / n ∧
        gridPoint p' = gridPoint p + (t : UnitAddCircle))
      fun p p' y ↦ (((√(m * g'))⁻¹ * hatAmplitude (cutJitter q (k + 1)) (gridPoint y - gridPoint p -
        ((‖gridPoint p' - gridPoint p‖ / 2 : ℝ) : UnitAddCircle)) : ℝ) : ℂ) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hpos : (0 : ℝ) < 3 / (4 * q * 2 ^ k) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rintro p p' ⟨t, ht₀, ht, h⟩
    exact inPairWindow_of_gridPoint_eq_add hm (hpos.le.trans ht₀) ht h
  · rintro p p' -
    have hh : (0 : ℝ) < m * g' :=
      mul_pos (Nat.cast_pos.2 (NeZero.pos m)) (Nat.cast_pos.2 hg')
    have h := sum_hatAmplitude_gridPoint_sq hq hg' (k + 1) hL
      (-gridPoint p - ((‖gridPoint p' - gridPoint p‖ / 2 : ℝ) : UnitAddCircle))
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt hh.le, sub_eq_add_neg, add_assoc] at h ⊢
    rw [h, Nat.cast_mul, inv_mul_cancel₀ hh.ne']
  · rintro p p' y ⟨t, ht₀, ht, h⟩ hy
    have hn₂ : (2 : ℝ) ≤ n := by
      obtain ⟨r, hr⟩ := hn
      have := NeZero.pos n
      exact_mod_cast (by omega : 2 ≤ n)
    have ht₂ : t ≤ 1 / 2 := ht.trans (one_div_le_one_div_of_le two_pos hn₂)
    rw [h, add_sub_cancel_left, norm_coe_eq_self (hpos.le.trans ht₀) ht₂] at hy
    have hy' := norm_lt_of_hatAmplitude_ne_zero (cutJitter_pos hq _)
      (right_ne_zero_of_mul (Complex.ofReal_ne_zero.1 hy))
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective
      (gridPoint y - gridPoint p - ((t / 2 : ℝ) : UnitAddCircle))
    change (a : UnitAddCircle) = _ at ha
    rw [← ha, UnitAddCircle.norm_eq] at hy'
    -- the jitter is less than half the distance of the two places
    have hε : cutJitter q (k + 1) < 3 / (4 * q * 2 ^ k) / 2 := by
      have h₁ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      have h₄ : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      rw [cutJitter, div_div, div_lt_div_iff₀ (by positivity) (by positivity), pow_succ, h₄]
      nlinarith [mul_pos hqR (pow_pos (two_pos (α := ℝ)) k),
        mul_le_mul_of_nonneg_left h₁ (mul_pos hqR (pow_pos (two_pos (α := ℝ)) k)).le]
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hy'
    refine inPairWindow_of_gridPoint_eq_add hm (u := t / 2 + (a - round a)) (by linarith)
      (by linarith) ?_
    have hz : ((round a : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round a, by simp⟩
    rw [AddCircle.coe_add, AddCircle.coe_sub, hz, ha]
    abel

/-! ### The gaps of the child places -/

/-- Where the law of the cuts does not vanish at the coarse places `x`, the child places of
neighbouring cuts are between `3 / (4 q 2 ^ k)` and `1 / n` turns apart, for every choice of the
children. This is the step ⟨1⟩3 of `module: cut-refinement.exists`. -/
theorem exists_gridPoint_childPlace_eq_add {m₀ : ℕ} [NeZero m₀] {ξ : Fin m₀ → ℝ} (h₀ : ξ 0 = 0)
    {q : ℕ} (hq : 0 < q) (hge : ∀ i, 1 / q ≤ nextCut ξ i - ξ i)
    (hlt : ∀ i, nextCut ξ i - ξ i < 1 / 16) (k : ℕ) {m n g g' M : ℕ} [NeZero m] [NeZero n]
    (hnk : n ≤ 8 * 2 ^ k) (hm : m = 2 * n) (hg' : 0 < g')
    (hg : 2 * g' = M * g) (hL : 64 * q * 4 ^ k ∣ n * g) {x : Fin (cutCount m₀ k) → ZMod n × Fin g}
    (hx : cutLaw ξ (cutJitter q) k (fun i ↦ gridPoint (x i)) ≠ 0) (c : Fin (cutCount m₀ k) → Fin M)
    (i : Fin (cutCount m₀ k)) :
    ∃ t : ℝ, 3 / (4 * q * 2 ^ k) ≤ t ∧ t ≤ 1 / n ∧
      gridPoint (childPlace m hg (x (i + 1)) (c (i + 1))) =
        gridPoint (childPlace m hg (x i) (c i)) + (t : UnitAddCircle) := by
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (gridPoint (x 0))
  obtain ⟨y, hy, -, hgap⟩ := exists_lift_of_cutLaw_ne_zero h₀ hq hge hlt k hx s hs
  have hj : i.val / 2 ^ k < m₀ :=
    Nat.div_lt_of_lt_mul (i.isLt.trans_eq (cutCount_eq m₀ k))
  have hgap := abs_le.1 (hgap i ⟨_, hj⟩ rfl)
  have hge := hge ⟨_, hj⟩
  have hlt := hlt ⟨_, hj⟩
  generalize nextCut ξ ⟨_, hj⟩ - ξ ⟨_, hj⟩ = γ at hgap hge hlt
  -- the next lift is a lift of the next point, also after the last cut
  have hnext : ((nextCut y i : ℝ) : UnitAddCircle) = gridPoint (x (i + 1)) := by
    rw [← hy (i + 1)]
    have h := nextCut_sub_one y (i + 1)
    rw [add_sub_cancel_right] at h
    obtain h | h := h <;> rw [h]
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hqR : (1 : ℝ) ≤ q := mod_cast hq
  have hP : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hh : (0 : ℝ) < m * g' := mul_pos (Nat.cast_pos.2 (NeZero.pos m)) (Nat.cast_pos.2 hg')
  -- the children move the gap by less than `1 / (n g)`
  have hδ : 2 ^ k * |(((c (i + 1)).val - (c i).val) / (m * g') : ℝ)| ≤ 1 / (64 * q) := by
    have hgpos : 0 < g := Fin.pos (x i).2
    have hng : (64 * q * 4 ^ k : ℝ) ≤ n * g :=
      mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos n) hgpos) hL
    have hM : (m * g' : ℝ) = M * (n * g) := by
      have h₁ : (m : ℝ) = 2 * n := mod_cast hm
      have h₂ : (2 * g' : ℝ) = M * g := mod_cast hg
      rw [h₁]; linear_combination (n : ℝ) * h₂
    have hc : |((c (i + 1)).val - (c i).val : ℝ)| ≤ M := by
      have h₁ : ((c (i + 1)).val : ℝ) ≤ M := mod_cast (c (i + 1)).isLt.le
      have h₂ : ((c i).val : ℝ) ≤ M := mod_cast (c i).isLt.le
      exact abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (c (i + 1)).val],
        by linarith [Nat.cast_nonneg (α := ℝ) (c i).val]⟩
    have h₄ : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (Fin.pos (c i))
    rw [abs_div, abs_of_pos hh, ← mul_div_assoc, div_le_div_iff₀ hh (by positivity), hM, one_mul]
    calc 2 ^ k * |((c (i + 1)).val - (c i).val : ℝ)| * (64 * q)
        ≤ 2 ^ k * M * (64 * q) := by gcongr
      _ = M * (64 * q * 2 ^ k) := by ring
      _ ≤ M * (64 * q * 4 ^ k) := by
        rw [h₄]; gcongr; exact le_mul_of_one_le_left (by positivity) hP
      _ ≤ M * (n * g) := by gcongr
  generalize hd : (((c (i + 1)).val - (c i).val) / (m * g') : ℝ) = δ at hδ
  have hδ' : |2 ^ k * δ| ≤ 1 / (64 * q) := by rwa [abs_mul, abs_of_pos (by positivity)]
  obtain ⟨hδ₁, hδ₂⟩ := abs_le.1 hδ'
  have e₁ : (1 : ℝ) / q = 64 * (1 / (64 * q)) := by field_simp
  have e₂ : (3 : ℝ) / (64 * q) = 3 * (1 / (64 * q)) := by ring
  have e₃ : (3 : ℝ) / (4 * q) = 48 * (1 / (64 * q)) := by field_simp; norm_num
  have e₄ : (1 : ℝ) / (64 * q) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e₀ : (0 : ℝ) < 1 / (64 * q) := by positivity
  refine ⟨nextCut y i - y i + δ, ?_, ?_, ?_⟩
  · rw [← div_div, div_le_iff₀' (by positivity)]
    linarith
  · have hnk' : (n : ℝ) ≤ 8 * 2 ^ k := mod_cast hnk
    have h : 2 ^ k * (nextCut y i - y i + δ) ≤ 1 / 8 := by linarith
    refine le_trans ?_ (one_div_le_one_div_of_le hnR hnk')
    rw [← div_div, le_div_iff₀' (by positivity)]
    exact h
  · rw [gridPoint_childPlace hm hg, gridPoint_childPlace hm hg, ← hnext, ← hy i,
      ← AddCircle.coe_add, ← AddCircle.coe_add, ← AddCircle.coe_add, ← hd]
    congr 1
    ring

end CftAnyons
