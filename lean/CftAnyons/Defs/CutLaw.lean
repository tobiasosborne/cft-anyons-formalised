/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.InterleavedLabels
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.AddCircle.Real
import CftAnyons.ForMathlib.AddCircleTentSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The law of the cuts

Stage `0` has `m` cuts of the circle, near a rotated copy of a reference partition. Each later
stage puts one new cut near the middle of every cell. The amplitude of a configuration is a product
of square roots of hats, one for each cut except the first. It is invariant under all rotations and
continuous, and on a grid that resolves the hats each factor is normalised. -/

@[expose] public section

namespace CftAnyons

/-- The number of cuts at stage `k`, starting from `m`. `db: cut-count` -/
def cutCount (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => 2 * cutCount m k

/-- The number of cuts at stage `k` in closed form. `db: cut-count` -/
theorem cutCount_eq (m k : ℕ) : cutCount m k = 2 ^ k * m := by
  induction k with
  | zero => simp [cutCount]
  | succ k ih => rw [cutCount, ih, pow_succ]; ring

/-- Every stage has a cut if stage `0` has one. `db: cut-count` -/
instance cutCount_neZero (m : ℕ) [hm : NeZero m] : ∀ k, NeZero (cutCount m k)
  | 0 => hm
  | k + 1 => ⟨mul_ne_zero two_ne_zero (cutCount_neZero m k).ne⟩

/-- The square root of the hat of half-width `ε` on the circle. The hat has integral one if
`0 < ε ≤ 1 / 2`. `db: hat-amplitude` -/
noncomputable def hatAmplitude (ε : ℝ) (u : UnitAddCircle) : ℝ := √(max 0 (1 - ‖u‖ / ε) / ε)

/-- The amplitude of a configuration of the cuts at stage `k`: cut `i` is near `x 0 + ξ i` at stage
`0`, and each new cut is near the middle of its cell. `db: cut-law` -/
noncomputable def cutLaw {m : ℕ} [NeZero m] (ξ : Fin m → ℝ) (ε : ℕ → ℝ) :
    ∀ k, (Fin (cutCount m k) → UnitAddCircle) → ℝ
  | 0, x => ∏ i ∈ (Finset.univ : Finset (Fin m)).erase 0,
      hatAmplitude (ε 0) (x i - x (0 : Fin m) - (ξ i : UnitAddCircle))
  | k + 1, z => cutLaw ξ ε k (z ∘ evenLabel) * ∏ i : Fin (cutCount m k),
      hatAmplitude (ε (k + 1)) (z (oddLabel i) - z (evenLabel i) -
        ((‖z (evenLabel (i + 1)) - z (evenLabel i)‖ / 2 : ℝ) : UnitAddCircle))

/-- The width of the jitter of the cuts that are new at stage `k`. The number `q` is the one
parameter of the schedule. `db: cut-jitter` -/
noncomputable def cutJitter (q k : ℕ) : ℝ := 1 / (64 * q * 4 ^ k)

/-- The common radius of all cuts at stage `k`. `db: cut-radius` -/
noncomputable def cutRadius (q k : ℕ) : ℝ := 1 / (16 * q * 2 ^ k)

/-! ### The hat -/

/-- The square root of a hat is continuous. `db: hat-amplitude` -/
@[fun_prop]
theorem continuous_hatAmplitude (ε : ℝ) : Continuous (hatAmplitude ε) := by
  unfold hatAmplitude; fun_prop

/-- Where the hat of half-width `ε` is not zero, the argument has distance less than `ε` to zero.
`db: hat-amplitude` -/
theorem norm_lt_of_hatAmplitude_ne_zero {ε : ℝ} (hε : 0 < ε) {u : UnitAddCircle}
    (h : hatAmplitude ε u ≠ 0) : ‖u‖ < ε := by
  by_contra hu
  refine h ?_
  have : 1 ≤ ‖u‖ / ε := (one_le_div hε).2 (not_lt.1 hu)
  rw [hatAmplitude, max_eq_left (by linarith), zero_div, Real.sqrt_zero]

/-- The hat is normalised on every translate of a grid that resolves it: if `ε = s / L ≤ 1 / 2` with
a natural number `s > 0`, the sum over the grid of spacing `1 / L` is `L`. `db: hat-amplitude` -/
theorem sum_hatAmplitude_sq {L s : ℕ} [NeZero L] (hs : 0 < s) (hsL : 2 * s ≤ L)
    (t : UnitAddCircle) :
    ∑ j : ZMod L, hatAmplitude (s / L) (ZMod.toAddCircle j + t) ^ 2 = L := by
  have hL : (L : ℝ) ≠ 0 := NeZero.ne _
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have h (u : UnitAddCircle) :
      hatAmplitude (s / L) u ^ 2 = max 0 (1 - ‖u‖ / (s / L)) / (s / L) :=
    Real.sq_sqrt (by positivity)
  simp only [h]
  rw [← Finset.sum_div, ZMod.sum_tent_toAddCircle_add hs hsL]
  field_simp

/-! ### The law -/

section law

variable {m : ℕ} [NeZero m] (ξ : Fin m → ℝ) (ε : ℕ → ℝ)

/-- The law is invariant under all rotations, not only those of a grid. `db: cut-law` -/
theorem cutLaw_add (u : UnitAddCircle) : ∀ k (x : Fin (cutCount m k) → UnitAddCircle),
    cutLaw ξ ε k (fun i ↦ x i + u) = cutLaw ξ ε k x
  | 0, x => by simp only [cutLaw, add_sub_add_right_eq_sub]
  | k + 1, z => by
    have h := cutLaw_add u k (z ∘ evenLabel)
    simp only [cutLaw, add_sub_add_right_eq_sub]
    exact congrArg (· * _) h

/-- The law is continuous in the configuration. `db: cut-law` -/
theorem continuous_cutLaw : ∀ k, Continuous (cutLaw ξ ε k)
  | 0 => by
    refine continuous_finsetProd _ fun i _ ↦ (continuous_hatAmplitude _).comp ?_
    exact ((continuous_apply i).sub (continuous_apply (0 : Fin m))).sub continuous_const
  | k + 1 => by
    refine ((continuous_cutLaw k).comp (by fun_prop)).mul (continuous_finsetProd _ fun i _ ↦
      (continuous_hatAmplitude _).comp ?_)
    have h (i j : Fin (cutCount m (k + 1))) :
        Continuous fun z : Fin (cutCount m (k + 1)) → UnitAddCircle ↦ z i - z j :=
      (continuous_apply i).sub (continuous_apply j)
    exact (h _ _).sub ((AddCircle.continuous_mk' (1 : ℝ)).comp ((h _ _).norm.div_const 2))

variable {ξ ε}

/-- At the reference cuts the law of stage `0` does not vanish. `db: cut-law` -/
theorem cutLaw_zero_ne (h₀ : ξ 0 = 0) (hε : 0 < ε 0) :
    cutLaw ξ ε 0 (fun i ↦ (ξ i : UnitAddCircle)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
  have : hatAmplitude (ε 0) 0 ≠ 0 := by
    simp only [hatAmplitude, norm_zero, zero_div, sub_zero, zero_le_one, max_eq_right]
    positivity
  simpa [h₀] using this

end law

/-! ### The schedule -/

section schedule

variable {q : ℕ}

/-- The jitter is positive. `db: cut-jitter` -/
theorem cutJitter_pos (hq : 0 < q) (k : ℕ) : 0 < cutJitter q k := by
  unfold cutJitter; positivity

/-- The radius is positive. `db: cut-radius` -/
theorem cutRadius_pos (hq : 0 < q) (k : ℕ) : 0 < cutRadius q k := by
  unfold cutRadius; positivity

/-- The radius halves from one stage to the next. `db: cut-jitter`, `db: cut-radius` -/
theorem cutRadius_eq_two_mul (q k : ℕ) : cutRadius q k = 2 * cutRadius q (k + 1) := by
  rw [cutRadius, cutRadius, pow_succ]; ring

/-- The radius is less than the length `1 / 8` of the shoulders of a two-copy transition.
`db: cut-jitter`, `db: cut-radius` -/
theorem cutRadius_lt {q : ℕ} (hq : 0 < q) (k : ℕ) : cutRadius q k < 1 / 8 := by
  have h : (1 : ℝ) ≤ q * 2 ^ k := by
    exact_mod_cast Nat.succ_le_of_lt (by positivity : 0 < q * 2 ^ k)
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- A grid of `L` points with `64 q 4^k ∣ L` resolves the hats of all stages up to `k`.
`db: cut-jitter` -/
theorem cutJitter_mul_grid {k L : ℕ} (hq : 0 < q) (hL : 64 * q * 4 ^ k ∣ L) {j : ℕ} (hj : j ≤ k) :
    ∃ s : ℕ, cutJitter q j * L = s := by
  obtain ⟨s, rfl⟩ := (mul_dvd_mul_left (64 * q) (pow_dvd_pow 4 hj)).trans hL
  refine ⟨s, ?_⟩
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [cutJitter]; push_cast; field_simp

end schedule

end CftAnyons
