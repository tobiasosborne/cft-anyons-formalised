/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LatticeMode
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.GCongr

/-!
# Local commutator bounds

Only nonzero cyclic separations within the commutator range contribute to a phase-weighted
sum. The phase difference supplies one inverse power of the ring size per forward difference.
-/

@[expose] public section

open Finset Function fwdDiff

namespace CftAnyons

/-- Each forward difference multiplies a geometric term by its base minus one.
`module: local-commutator-bound.fdiff_geometric` -/
theorem fwdDiff_iter_sum_zpow_smul {G ι : Type*} [AddCommGroup G] [Module ℂ G] [Fintype ι]
    (z : ι → ℂ) (hz : ∀ x, z x ≠ 0) (c : ι → G) (p : ℕ) (m : ℤ) :
    ((Δ_[1])^[p] (fun m : ℤ ↦ ∑ x, (z x ^ m) • c x)) m =
      ∑ x, (z x ^ m * (z x - 1) ^ p) • c x := by
  induction p generalizing m with
  | zero => simp
  | succ p ih =>
    simp only [iterate_succ_apply', fwdDiff, ih, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sub_smul, zpow_add_one₀ (hz x), pow_succ]
    congr 1
    ring

/-- The bracket of lattice modes is a Fourier sum of density commutators.
`module: local-commutator-bound.mode_bracket` -/
theorem latticeMode_lie {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] {N : ℕ} [NeZero N]
    (ℓ ℓ' : ZMod N → 𝔄) (s s' : ℤ) (a a' : ℝ) (m n : ℤ) :
    ⁅latticeMode ℓ s a m, latticeMode ℓ' s' a' n⁆ =
      ∑ j, ∑ l, ZMod.stdAddChar (((s * m : ℤ) : ZMod N) * j +
        ((s' * n : ℤ) : ZMod N) * l) • ⁅ℓ j, ℓ' l⁆ := by
  rw [lie_latticeMode_latticeMode]
  simp only [latticeMode, Complex.ofReal_zero, zero_smul, ite_self, add_zero, Ring.lie_def,
    sum_mul_sum, smul_mul_smul_comm, AddChar.map_add_eq_mul, smul_sub, sum_sub_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ by rw [mul_comm (ZMod.stdAddChar _)]

/-- The phase at cyclic distance `d` differs from one by at most `2πd / N`. -/
private theorem norm_stdAddChar_sub_one_le {N : ℕ} [NeZero N] (x : ZMod N)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ‖ZMod.stdAddChar ((s : ZMod N) * x) - 1‖ ≤ 2 * Real.pi * x.valMinAbs.natAbs / N := by
  have hcast : ((s * x.valMinAbs : ℤ) : ZMod N) = (s : ZMod N) * x := by simp
  have habs : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [← hcast, ZMod.stdAddChar_coe]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((s * x.valMinAbs : ℤ) : ℂ) / N =
      Complex.I * ((2 * Real.pi * ((s : ℝ) * (x.valMinAbs : ℝ)) / N : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, habs, one_mul,
    abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N), Nat.cast_natAbs, Int.cast_abs]

/-- A site has at most `2 * R` other sites within cyclic distance `R`, for every `N`. -/
private theorem card_nearby_le {N : ℕ} [NeZero N] (R : ℕ) (j : ZMod N) :
    (univ.filter fun l : ZMod N ↦ (j - l).valMinAbs ≠ 0 ∧
      (j - l).valMinAbs.natAbs ≤ R).card ≤ 2 * R := by
  classical
  let t := (Icc (-(R : ℤ)) R).erase 0
  have hcard : t.card = 2 * R := by
    rw [card_erase_of_mem (by simp : (0 : ℤ) ∈ Icc (-(R : ℤ)) R), Int.card_Icc]
    omega
  rw [← hcard]
  refine card_le_card_of_injOn (fun l ↦ (j - l).valMinAbs) ?_
    ((ZMod.injective_valMinAbs.comp (sub_right_injective (b := j))).injOn)
  intro l hl
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hl
  simp only [t, mem_coe, mem_erase, mem_Icc]
  exact ⟨hl.1, abs_le.mp (by simpa only [Int.abs_eq_natAbs, Int.ofNat_le] using hl.2)⟩

/-- The commutator of two elements of norm at most `M` has norm at most `2 * M ^ 2`. -/
private theorem norm_mul_sub_mul_le {𝔄 : Type*} [NormedRing 𝔄] {x y : 𝔄} {M : ℝ}
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖x * y - y * x‖ ≤ 2 * M ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  calc
    _ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ M * M + M * M := by gcongr
    _ = _ := by ring

/-- A phase-weighted sum of bounded commutators of range `R` is bounded by the number of
contributing pairs times a uniform bound on each term.
`module: local-commutator-bound.bound` -/
theorem norm_sum_commutator_phase_le {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]
    {N R : ℕ} [NeZero N] (a b : ZMod N → 𝔄) (M : ℝ) (ha : ∀ j, ‖a j‖ ≤ M)
    (hb : ∀ l, ‖b l‖ ≤ M) (hR : CommRange R a b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (p : ℕ) (hp : 1 ≤ p) (u : ZMod N → ZMod N → ℂ) (hu : ∀ j l, ‖u j l‖ ≤ 1) :
    ‖∑ j, ∑ l, (u j l * (ZMod.stdAddChar ((s : ZMod N) * (j - l)) - 1) ^ p) •
      (a j * b l - b l * a j)‖ ≤ 4 * R * M ^ 2 * N * (2 * Real.pi * R / N) ^ p := by
  classical
  let w (j l : ZMod N) := (u j l *
    (ZMod.stdAddChar ((s : ZMod N) * (j - l)) - 1) ^ p) • (a j * b l - b l * a j)
  let κ : ℝ := (2 * Real.pi * R / N) ^ p * (2 * M ^ 2)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hinner (j : ZMod N) : ‖∑ l, w j l‖ ≤ (2 * (R : ℝ)) * κ := by
    let S := univ.filter fun l : ZMod N ↦ (j - l).valMinAbs ≠ 0 ∧
      (j - l).valMinAbs.natAbs ≤ R
    have hsum : ∑ l ∈ S, w j l = ∑ l, w j l := by
      apply sum_subset (filter_subset _ _)
      intro l _ hl
      simp only [mem_filter, mem_univ, true_and, not_and_or, not_not] at hl
      rcases hl with hzero | hfar
      · rw [ZMod.valMinAbs_eq_zero] at hzero
        simp [w, hzero, zero_pow (Nat.ne_of_gt hp)]
      · have hbzero := hR j l (lt_of_not_ge hfar)
        rw [Ring.lie_def] at hbzero
        simp [w, hbzero]
    have hterm (l : ZMod N) (hl : l ∈ S) : ‖w j l‖ ≤ κ := by
      have hdist : ((j - l).valMinAbs.natAbs : ℝ) ≤ R := by
        exact_mod_cast (mem_filter.mp hl).2.2
      have hphase : ‖ZMod.stdAddChar ((s : ZMod N) * (j - l)) - 1‖ ≤
          2 * Real.pi * R / N := by
        refine (norm_stdAddChar_sub_one_le (j - l) s hs).trans ?_
        gcongr
      have hcomm := norm_mul_sub_mul_le (ha j) (hb l)
      dsimp [w, κ]
      calc
        _ ≤ ‖u j l‖ * ‖ZMod.stdAddChar ((s : ZMod N) * (j - l)) - 1‖ ^ p *
            ‖a j * b l - b l * a j‖ := by rw [← norm_pow, ← norm_mul]; exact norm_smul_le _ _
        _ ≤ 1 * (2 * Real.pi * R / N) ^ p * (2 * M ^ 2) := by gcongr; exact hu j l
        _ = _ := by rw [one_mul]
    rw [← hsum]
    calc
      _ ≤ ∑ l ∈ S, ‖w j l‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ S, κ := sum_le_sum hterm
      _ = S.card * κ := by simp
      _ ≤ (2 * (R : ℝ)) * κ := by
        have hcard : (S.card : ℝ) ≤ (2 : ℝ) * R := by exact_mod_cast card_nearby_le R j
        exact mul_le_mul_of_nonneg_right hcard hκ
  change ‖∑ j, ∑ l, w j l‖ ≤ _
  calc
    _ ≤ ∑ j, ‖∑ l, w j l‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N, (2 * (R : ℝ)) * κ := sum_le_sum fun j _ ↦ hinner j
    _ = _ := by simp [κ, ZMod.card]; ring

end CftAnyons
