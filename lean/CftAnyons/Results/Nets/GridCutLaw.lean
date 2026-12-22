/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleCuts
public import CftAnyons.Defs.CutLaw
public import CftAnyons.Defs.CutLetters
import CftAnyons.ForMathlib.AddCircleGridProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The law of the cuts on a grid: normalisation and gaps

A configuration of cuts with nonzero amplitude keeps its cyclic order and, scaled by `2 ^ k`, nearly
the gaps of the reference partition. The squares of the amplitudes over all configurations on a grid
that resolves the hats add up to the number of configurations.

The induction for the gaps carries the bound `(3 - 1 / 2 ^ k) / (64 q)`. -/

@[expose] public section

namespace CftAnyons

/-! ### Lifts -/

/-- A point of the circle at distance less than `ε` to zero has a lift in `(-ε, ε)`. -/
private theorem exists_lift_abs_lt {u : UnitAddCircle} {ε : ℝ} (h : ‖u‖ < ε) :
    ∃ δ : ℝ, (δ : UnitAddCircle) = u ∧ |δ| < ε := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨a - round a, ?_, (UnitAddCircle.norm_eq (x := a)) ▸ h⟩
  have h₀ : ((round a : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round a, by simp⟩
  rw [AddCircle.coe_sub, h₀, sub_zero]

private theorem coe_nextCut_sub {n : ℕ} [NeZero n] {x : Fin n → UnitAddCircle} {y : Fin n → ℝ}
    (hy : ∀ i, (y i : UnitAddCircle) = x i) (i : Fin n) :
    ((nextCut y i - y i : ℝ) : UnitAddCircle) = x (i + 1) - x i := by
  rw [AddCircle.coe_sub, hy, nextCut]
  split_ifs with h
  · rw [hy]
  · have h₀ : i + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Fin.val_zero,
        show i.val + 1 = n by omega, Nat.mod_self]
    rw [AddCircle.coe_add_period, hy, h₀]

private theorem evenLabel_zero {n : ℕ} [NeZero n] : evenLabel (0 : Fin n) = 0 :=
  Fin.ext (by rw [val_evenLabel, Fin.val_zero, Fin.val_zero])

private theorem nextCut_interleave_evenLabel {n : ℕ} [NeZero n] (x y : Fin n → ℝ) (i : Fin n) :
    nextCut (interleave x y) (evenLabel i) = y i := by
  rw [nextCut, ite_eq_left (by rw [val_evenLabel]; omega), evenLabel_add_one, interleave_oddLabel]

private theorem nextCut_interleave_oddLabel {n : ℕ} [NeZero n] (x y : Fin n → ℝ) (i : Fin n) :
    nextCut (interleave x y) (oddLabel i) = nextCut x i := by
  rw [nextCut, nextCut, oddLabel_add_one, interleave_evenLabel, ← evenLabel_zero,
    interleave_evenLabel, val_oddLabel]
  exact if_congr (by omega) rfl rfl

section gaps

variable {m : ℕ} [NeZero m] {ξ : Fin m → ℝ} {q : ℕ}

/-- A configuration of stage `0` with nonzero amplitude has lifts within the jitter of the rotated
reference partition. `module: grid-cut-law.anchor` -/
theorem exists_lift_near_of_cutLaw_zero_ne_zero (h₀ : ξ 0 = 0) (hq : 0 < q)
    {x : Fin m → UnitAddCircle} (hx : cutLaw ξ (cutJitter q) 0 x ≠ 0) (s : ℝ)
    (hs : (s : UnitAddCircle) = x 0) :
    ∃ y : Fin m → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧ y 0 = s ∧
      ∀ i, |y i - (s + ξ i)| < cutJitter q 0 := by
  have hε := cutJitter_pos hq 0
  have key (i : Fin m) : ∃ y : ℝ, (y : UnitAddCircle) = x i ∧ (i = 0 → y = s) ∧
      |y - (s + ξ i)| < cutJitter q 0 := by
    by_cases hi : i = 0
    · subst hi
      exact ⟨s, hs, fun _ ↦ rfl, by simpa [h₀] using hε⟩
    · obtain ⟨δ, hδ, hδ'⟩ := exists_lift_abs_lt (norm_lt_of_hatAmplitude_ne_zero hε
        (Finset.prod_ne_zero_iff.1 hx i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)))
      refine ⟨s + ξ i + δ, ?_, fun h ↦ absurd h hi, by rwa [add_sub_cancel_left]⟩
      rw [AddCircle.coe_add, AddCircle.coe_add, hδ, hs]
      abel
  choose y hy hy₀ hy' using key
  exact ⟨y, hy, hy₀ 0 rfl, hy'⟩

private theorem gaps_zero (h₀ : ξ 0 = 0) (hq : 0 < q) {x : Fin m → UnitAddCircle}
    (hx : cutLaw ξ (cutJitter q) 0 x ≠ 0) (s : ℝ) (hs : (s : UnitAddCircle) = x 0) :
    ∃ y : Fin m → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧ y 0 = s ∧
      ∀ i, |(nextCut y i - y i) - (nextCut ξ i - ξ i)| ≤ 2 * cutJitter q 0 := by
  obtain ⟨y, hy, hy₀, h⟩ := exists_lift_near_of_cutLaw_zero_ne_zero h₀ hq hx s hs
  refine ⟨y, hy, hy₀, fun i ↦ ?_⟩
  have hn : |nextCut y i - (s + nextCut ξ i)| < cutJitter q 0 := by
    unfold nextCut
    split_ifs
    · exact h _
    · rw [← add_assoc, add_sub_add_right_eq_sub]
      exact h 0
  have hi := abs_lt.1 (h i)
  have hn := abs_lt.1 hn
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The gaps of one more stage, from lifts of the old cuts with gaps below half a turn. -/
private theorem gaps_step {N : ℕ} [NeZero N] {z : Fin (2 * N) → UnitAddCircle} {ε : ℝ} (hε : 0 < ε)
    (hz : ∏ i, hatAmplitude ε (z (oddLabel i) - z (evenLabel i) -
      ((‖z (evenLabel (i + 1)) - z (evenLabel i)‖ / 2 : ℝ) : UnitAddCircle)) ≠ 0)
    {Y : Fin N → ℝ} (hY : ∀ i, (Y i : UnitAddCircle) = z (evenLabel i))
    (hpos : ∀ i, 0 < nextCut Y i - Y i) (hlt : ∀ i, nextCut Y i - Y i < 1 / 2) :
    ∃ y : Fin (2 * N) → ℝ, (∀ l, (y l : UnitAddCircle) = z l) ∧ y 0 = Y 0 ∧
      ∀ i, |(nextCut y (evenLabel i) - y (evenLabel i)) - (nextCut Y i - Y i) / 2| < ε ∧
        |(nextCut y (oddLabel i) - y (oddLabel i)) - (nextCut Y i - Y i) / 2| < ε := by
  have key (i : Fin N) : ∃ δ : ℝ,
      ((Y i + (nextCut Y i - Y i) / 2 + δ : ℝ) : UnitAddCircle) = z (oddLabel i) ∧ |δ| < ε := by
    obtain ⟨δ, hδ, hδ'⟩ := exists_lift_abs_lt (norm_lt_of_hatAmplitude_ne_zero hε
      (Finset.prod_ne_zero_iff.1 hz i (Finset.mem_univ _)))
    have hnorm : ‖z (evenLabel (i + 1)) - z (evenLabel i)‖ = nextCut Y i - Y i := by
      rw [← coe_nextCut_sub (x := fun i ↦ z (evenLabel i)) hY i,
        (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2, abs_of_pos (hpos i)]
      rw [abs_of_pos (hpos i), abs_one]
      exact (hlt i).le
    refine ⟨δ, ?_, hδ'⟩
    rw [AddCircle.coe_add, AddCircle.coe_add, hδ, hnorm, hY]
    abel
  choose δ hδ hδ' using key
  refine ⟨interleave Y fun i ↦ Y i + (nextCut Y i - Y i) / 2 + δ i, fun l ↦ ?_, ?_, fun i ↦ ?_⟩
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_evenLabel_or_oddLabel l
    · rw [interleave_evenLabel, hY]
    · rw [interleave_oddLabel, hδ]
  · rw [← evenLabel_zero, interleave_evenLabel]
  · rw [nextCut_interleave_evenLabel, nextCut_interleave_oddLabel, interleave_evenLabel,
      interleave_oddLabel]
    have h := abs_lt.1 (hδ' i)
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

private theorem gaps_aux (h₀ : ξ 0 = 0) (hq : 0 < q) (hge : ∀ i, 1 / q ≤ nextCut ξ i - ξ i)
    (hlt : ∀ i, nextCut ξ i - ξ i < 1 / 16) : ∀ (k : ℕ)
    {x : Fin (cutCount m k) → UnitAddCircle} (_ : cutLaw ξ (cutJitter q) k x ≠ 0) (s : ℝ)
    (_ : (s : UnitAddCircle) = x 0),
    ∃ y : Fin (cutCount m k) → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧ y 0 = s ∧
      ∀ (i : Fin (cutCount m k)) (j : Fin m), i.val / 2 ^ k = j.val →
        |2 ^ k * (nextCut y i - y i) - (nextCut ξ j - ξ j)| ≤ (3 - 1 / 2 ^ k) * cutJitter q 0
  | 0, x, hx, s, hs => by
    obtain ⟨y, hy, hy₀, h⟩ := gaps_zero h₀ hq hx s hs
    refine ⟨y, hy, hy₀, fun i j hij ↦ ?_⟩
    obtain rfl : i = j := Fin.ext (by simpa using hij)
    have := h i
    norm_num
    exact this
  | k + 1, z, hz, s, hs => by
    obtain ⟨hF, hp⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨Y, hY, hY₀, hgap⟩ := gaps_aux h₀ hq hge hlt k hF s
      (hs.trans (congrArg z evenLabel_zero.symm))
    have hA : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have hε := cutJitter_pos hq 0
    have hεq : 1 / (q : ℝ) = 64 * cutJitter q 0 := by
      have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      rw [cutJitter]; field_simp
    have hd (i : Fin (cutCount m k)) :
        0 < nextCut Y i - Y i ∧ nextCut Y i - Y i < 1 / 2 := by
      have hj : i.val / 2 ^ k < m :=
        Nat.div_lt_of_lt_mul (i.isLt.trans_eq (cutCount_eq m k))
      have h := abs_le.1 (hgap i ⟨_, hj⟩ rfl)
      have h₁ := hge ⟨_, hj⟩
      have h₂ := hlt ⟨_, hj⟩
      have h₃ : (3 - 1 / 2 ^ k) * cutJitter q 0 ≤ 3 * cutJitter q 0 :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hε.le
      have hpos : 0 < nextCut Y i - Y i :=
        pos_of_mul_pos_right (a := (2 : ℝ) ^ k) (by linarith) (by positivity)
      exact ⟨hpos, by linarith [le_mul_of_one_le_left hpos.le hA]⟩
    obtain ⟨y, hy, hy₀, h⟩ := gaps_step (cutJitter_pos hq (k + 1)) hp hY (fun i ↦ (hd i).1)
      fun i ↦ (hd i).2
    refine ⟨y, hy, hy₀.trans hY₀, fun l j hlj ↦ ?_⟩
    have main {d e : ℝ} (hd : |2 ^ k * d - (nextCut ξ j - ξ j)| ≤ (3 - 1 / 2 ^ k) * cutJitter q 0)
        (he : |e - d / 2| < cutJitter q (k + 1)) :
        |2 ^ (k + 1) * e - (nextCut ξ j - ξ j)| ≤ (3 - 1 / 2 ^ (k + 1)) * cutJitter q 0 := by
      have h₁ : 2 ^ (k + 1) * |e - d / 2| ≤ 1 / 2 ^ (k + 1) * cutJitter q 0 := by
        refine (mul_le_mul_of_nonneg_left he.le (by positivity)).trans_eq ?_
        rw [cutJitter, cutJitter, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        field_simp
      have h₂ : 1 / 2 ^ k * cutJitter q 0 = 2 * (1 / 2 ^ (k + 1) * cutJitter q 0) := by
        rw [pow_succ]; field_simp
      calc _ = |(2 ^ k * d - (nextCut ξ j - ξ j)) + 2 ^ (k + 1) * (e - d / 2)| := by
            congr 1; ring
        _ ≤ (3 - 1 / 2 ^ k) * cutJitter q 0 + 1 / 2 ^ (k + 1) * cutJitter q 0 := by
            refine (abs_add_le _ _).trans (add_le_add hd ?_)
            rwa [abs_mul, abs_of_pos (by positivity)]
        _ = _ := by rw [sub_mul, sub_mul, h₂]; ring
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hlj
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_evenLabel_or_oddLabel l
    · rw [val_evenLabel, show 2 * i.val / 2 = i.val by omega] at hlj
      exact main (hgap i j hlj) (h i).1
    · rw [val_oddLabel, show (2 * i.val + 1) / 2 = i.val by omega] at hlj
      exact main (hgap i j hlj) (h i).2

/-- A configuration of stage `k` with nonzero amplitude has lifts whose gaps, scaled by `2 ^ k`, are
nearly those of the reference partition. `module: grid-cut-law.gaps` -/
theorem exists_lift_of_cutLaw_ne_zero (h₀ : ξ 0 = 0) (hq : 0 < q)
    (hge : ∀ i, 1 / q ≤ nextCut ξ i - ξ i) (hlt : ∀ i, nextCut ξ i - ξ i < 1 / 16) (k : ℕ)
    {x : Fin (cutCount m k) → UnitAddCircle} (hx : cutLaw ξ (cutJitter q) k x ≠ 0) (s : ℝ)
    (hs : (s : UnitAddCircle) = x 0) :
    ∃ y : Fin (cutCount m k) → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧ y 0 = s ∧
      ∀ (i : Fin (cutCount m k)) (j : Fin m), i.val / 2 ^ k = j.val →
        |2 ^ k * (nextCut y i - y i) - (nextCut ξ j - ξ j)| ≤ 3 / (64 * q) := by
  obtain ⟨y, hy, hy₀, h⟩ := gaps_aux h₀ hq hge hlt k hx s hs
  refine ⟨y, hy, hy₀, fun i j hij ↦ (h i j hij).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
    (cutJitter_pos hq 0).le).trans_eq ?_
  rw [cutJitter, pow_zero, mul_one, mul_one_div]

end gaps

/-! ### Normalisation -/

section grid

variable {n g : ℕ} [NeZero n] {q : ℕ}

/-- The sum over all places for one label. `module: grid-cut-law.one_label` -/
theorem sum_hatAmplitude_gridPoint_sq (hq : 0 < q) (hg : 0 < g) (j : ℕ)
    (hL : 64 * q * 4 ^ j ∣ n * g) (t : UnitAddCircle) :
    ∑ p : ZMod n × Fin g, hatAmplitude (cutJitter q j) (gridPoint p + t) ^ 2 =
      ((n * g : ℕ) : ℝ) := by
  have hng : 0 < n * g := Nat.mul_pos (NeZero.pos n) hg
  have : NeZero (n * g) := ⟨hng.ne'⟩
  obtain ⟨s, hs⟩ := hL
  have hs₀ : 0 < s := Nat.pos_of_ne_zero fun h ↦ hng.ne' (by rw [hs, h, mul_zero])
  have hc : 2 ≤ 64 * q * 4 ^ j := by
    have := Nat.mul_pos hq (Nat.pow_pos (n := j) four_pos)
    rw [mul_assoc]; omega
  have hε : cutJitter q j = s / (n * g : ℕ) := by
    have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have : (s : ℝ) ≠ 0 := by exact_mod_cast hs₀.ne'
    rw [hs, cutJitter]; push_cast; field_simp
  rw [hε]
  exact (ZMod.sum_toAddCircle_add_fin fun u ↦ hatAmplitude (s / (n * g : ℕ)) (u + t) ^ 2).trans
    (sum_hatAmplitude_sq hs₀ ((Nat.mul_le_mul_right s hc).trans_eq hs.symm) t)

/-- A sum over the lists of length `2 N` is a double sum over the entries at even and odd labels. -/
private theorem sum_interleave {X : Type*} [Fintype X] {N : ℕ} (f : (Fin (2 * N) → X) → ℝ) :
    ∑ z, f z = ∑ u : Fin N → X, ∑ w : Fin N → X, f (interleave u w) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun p : (Fin N → X) × (Fin N → X) ↦ interleave p.1 p.2)
    ⟨fun p p' h ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_), fun z ↦
      ⟨(z ∘ evenLabel, z ∘ oddLabel), funext fun l ↦ ?_⟩⟩ _ _ fun _ ↦ rfl).symm
  · simpa using congrFun h (evenLabel i)
  · simpa using congrFun h (oddLabel i)
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_evenLabel_or_oddLabel l <;> simp

/-- Labels that are summed independently, each with the sum `c`. -/
private theorem sum_prod_eq_pow {X : Type*} [Fintype X] {N : ℕ} {f : Fin N → X → ℝ} {c : ℝ}
    (h : ∀ i, ∑ p, f i p = c) : ∑ w : Fin N → X, ∏ i, f i (w i) = c ^ N := by
  classical
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [h]

private theorem sum_cutLaw_zero_sq {m : ℕ} [NeZero m] (ξ : Fin m → ℝ) (hq : 0 < q) (hg : 0 < g)
    (hL : 64 * q * 4 ^ 0 ∣ n * g) :
    ∑ x : Fin m → ZMod n × Fin g, cutLaw ξ (cutJitter q) 0 (fun i ↦ gridPoint (x i)) ^ 2 =
      ((n * g : ℕ) : ℝ) ^ m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  have h (x₀ : ZMod n × Fin g) (x : Fin m → ZMod n × Fin g) :
      cutLaw ξ (cutJitter q) 0
          (fun i ↦ gridPoint (Fin.cons (α := fun _ ↦ ZMod n × Fin g) x₀ x i)) ^ 2 =
        ∏ i, hatAmplitude (cutJitter q 0)
          (gridPoint (x i) + (-gridPoint x₀ - (ξ i.succ : UnitAddCircle))) ^ 2 := by
    rw [Finset.prod_pow]
    refine congrArg (· ^ 2) ?_
    change ∏ i ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0, _ = _
    rw [Fin.univ_succ, Finset.erase_cons, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ congrArg _ ?_
    change gridPoint (x i) - gridPoint x₀ - (ξ i.succ : UnitAddCircle) = _
    abel
  rw [← (Fin.consEquiv fun _ ↦ ZMod n × Fin g).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, h]
  rw [Finset.sum_congr rfl fun x₀ _ ↦ sum_prod_eq_pow fun i ↦
    sum_hatAmplitude_gridPoint_sq hq hg 0 hL (-gridPoint x₀ - (ξ i.succ : UnitAddCircle))]
  simp [ZMod.card, pow_succ']

/-- The squares of the amplitudes over all configurations on a grid that resolves the hats add up to
the number of configurations. `module: grid-cut-law.normalised` -/
theorem sum_cutLaw_sq {m : ℕ} [NeZero m] (ξ : Fin m → ℝ) (hq : 0 < q) (hg : 0 < g) (k : ℕ)
    (hL : 64 * q * 4 ^ k ∣ n * g) :
    ∑ x : Fin (cutCount m k) → ZMod n × Fin g,
      cutLaw ξ (cutJitter q) k (fun i ↦ gridPoint (x i)) ^ 2 =
      ((n * g : ℕ) : ℝ) ^ cutCount m k := by
  induction k with
  | zero => exact sum_cutLaw_zero_sq ξ hq hg hL
  | succ k ih =>
    have h (u w : Fin (cutCount m k) → ZMod n × Fin g) :
        cutLaw ξ (cutJitter q) (k + 1) (fun i ↦ gridPoint (interleave u w i)) ^ 2 =
          cutLaw ξ (cutJitter q) k (fun i ↦ gridPoint (u i)) ^ 2 *
            ∏ i, hatAmplitude (cutJitter q (k + 1)) (gridPoint (w i) + (-gridPoint (u i) -
              ((‖gridPoint (u (i + 1)) - gridPoint (u i)‖ / 2 : ℝ) : UnitAddCircle))) ^ 2 := by
      have h₁ : (fun i ↦ gridPoint (interleave u w i)) ∘ evenLabel = fun i ↦ gridPoint (u i) :=
        funext fun i ↦ by rw [Function.comp_apply, interleave_evenLabel]
      rw [Finset.prod_pow, ← mul_pow]
      refine congrArg (· ^ 2)
        (congrArg₂ (· * ·) (congrArg _ h₁) (Finset.prod_congr rfl fun i _ ↦ ?_))
      simp only [interleave_evenLabel, interleave_oddLabel, sub_eq_add_neg, add_assoc]
    refine (sum_interleave _).trans ?_
    simp only [h, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun u _ ↦ congrArg _ (sum_prod_eq_pow fun i ↦
      sum_hatAmplitude_gridPoint_sq hq hg (k + 1) hL _), ← Finset.sum_mul,
      ih ((mul_dvd_mul_left _ (pow_dvd_pow 4 k.le_succ)).trans hL), ← pow_add, ← two_mul]
    rfl

end grid

end CftAnyons
