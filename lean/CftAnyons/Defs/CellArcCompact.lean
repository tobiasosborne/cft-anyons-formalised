/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleNet
import Mathlib.Order.Interval.Set.Union

/-! # Cells inside open arcs and subdivision of cells -/

@[expose] public section

open Set Filter
open scoped Topology

namespace CftAnyons

/-- Two consecutive children partition their parent cell. `db: cell-bin` -/
theorem cellBin_halves (n : ℕ) [NeZero n] [NeZero (2 * n)] (p : ZMod n) :
    cellBin (2 * n) (2 * (p.val : ZMod (2 * n))) ∪
      cellBin (2 * n) (2 * (p.val : ZMod (2 * n)) + 1) = cellBin n p := by
  have hp := p.val_lt
  have hz : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h0 : (2 * (p.val : ZMod (2 * n))).val = 2 * p.val := by
    rw [← Nat.cast_ofNat (R := ZMod (2 * n)) (n := 2), ← Nat.cast_mul]
    apply ZMod.val_natCast_of_lt
    change 2 * p.val < 2 * n
    omega
  have h1 : (2 * (p.val : ZMod (2 * n)) + 1).val = 2 * p.val + 1 := by
    rw [← Nat.cast_ofNat (R := ZMod (2 * n)) (n := 2), ← Nat.cast_mul,
      ← Nat.cast_one, ← Nat.cast_add]
    apply ZMod.val_natCast_of_lt
    change 2 * p.val + 1 < 2 * n
    omega
  rw [cellBin, cellBin, cellBin, h0, h1, ← Set.image_union]
  rw [Set.Ico_union_Ico_eq_Ico (by gcongr; omega) (by gcongr; omega)]
  congr 2 <;> (push_cast; field_simp)
  ring

private theorem turnPoint_periodic : Function.Periodic circleTurnPoint 1 := by
  intro t
  simp [circleTurnPoint, mul_add, Circle.exp_add]

/-- Every proper arc contains the closure of a cell for all sufficiently fine rings.
`db: cell-arc` -/
theorem exists_cellArc_compactlyInside (J : ProperArc) {n : ℕ → ℕ} [∀ k, NeZero (n k)]
    (hn : Tendsto n atTop atTop) : ∀ᶠ k in atTop, ∃ (j : ZMod (n k)) (r : ℕ) (hr : 0 < r)
      (hrn : r < n k), (cellArc (n k) r j hr hrn).CompactlyInside J := by
  obtain ⟨p, hp⟩ := J.isConnected.nonempty
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (netCayley p)
  let s := θ / (2 * Real.pi)
  have hs : circleTurnPoint s = p := by
    have hπ : 2 * Real.pi ≠ 0 := by positivity
    rw [circleTurnPoint, show 2 * Real.pi * s = θ by dsimp [s]; field_simp, hθ]
    exact netCayley.symm_apply_apply p
  let t := Int.fract s
  have ht : circleTurnPoint t ∈ J := by
    have he := turnPoint_periodic.sub_int_mul_eq (x := s) ⌊s⌋
    have ht' : circleTurnPoint t = p := by
      simpa only [t, Int.fract, mul_one, hs] using he
    rwa [ht']
  have ht₀ : 0 ≤ t := Int.fract_nonneg _
  have ht₁ : t < 1 := Int.fract_lt_one _
  have hc : Continuous circleTurnPoint :=
    netCayley.symm.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (J.isOpen.preimage hc) t ht
  let δ := min ε (1 - t)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr ht₁)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  filter_upwards [hn.eventually (eventually_ge_atTop (max 2 N))] with k hk
  let m := n k
  have hmk : 1 < m := lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _ |>.trans hk)
  have hm : 0 < (m : ℝ) := by exact_mod_cast zero_lt_one.trans hmk
  have hmesh : 2 / (m : ℝ) < δ := by
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast (le_max_right 2 N).trans hk
    have h := (div_lt_iff₀ hδ).mp (hN.trans_le hNm)
    exact (div_lt_iff₀ hm).mpr (by linarith)
  let j := ⌈t * (m : ℝ)⌉₊
  have hstart : t ≤ (j : ℝ) / m := (le_div_iff₀ hm).mpr (Nat.le_ceil _)
  have hend : ((j : ℝ) + 1) / m < t + 2 / m := by
    calc
      _ < (t * (m : ℝ) + 2) / m := by
        apply div_lt_div_of_pos_right _ hm
        linarith [Nat.ceil_lt_add_one (mul_nonneg ht₀ hm.le)]
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hm.ne']
  have hj : j < m := by
    have he : ((j : ℝ) + 1) / m < 1 := by
      have := hmesh.trans_le (min_le_right ε (1 - t))
      linarith
    have := (div_lt_one hm).mp he
    exact_mod_cast (show (j : ℝ) < m by linarith)
  refine ⟨(j : ZMod m), 1, one_pos, hmk, ?_⟩
  rw [ProperArc.CompactlyInside, closure_cellArc, ZMod.val_natCast_of_lt hj]
  rintro _ ⟨u, hu, rfl⟩
  apply hb
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hstart.trans hu.1))]
  push_cast at hu
  have := hmesh.trans_le (min_le_left ε (1 - t))
  linarith [hu.2]

end CftAnyons
