/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CutLetters
public import CftAnyons.Defs.MovingVacuum
public import CftAnyons.Defs.ShortArc
import CftAnyons.Defs.WindowPlacement
import CftAnyons.ForMathlib.AddCircleLift
import CftAnyons.Results.Nets.GridCutLaw
import CftAnyons.Results.Nets.RunCollar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cuts near the anchor are in a run of bins in the complement of an arc

For equidistant reference cuts the `6 * 2 ^ k` cuts of stage `k` on each side of the cut `0` are
within `63 / (10 m)` turns of it, for every configuration that the law allows. So they lie in a run
of bins around the middle `β` of the complement of a short arc, if the cut `0` is near `β`. -/

@[expose] public section

open Filter Set

namespace CftAnyons

/-! ### The complement of a short arc -/

/-- The complement of an arc shorter than `ℓ` contains an interval of turns of half-width `δ`, if
`ℓ + 2 δ ≤ 1`. Auxiliary to `module: sector-exterior-comparison.codes`. -/
theorem ProperArc.IsShorterThan.exists_middle {I : ProperArc} {ℓ δ : ℝ} (hI : I.IsShorterThan ℓ)
    (h : ℓ + 2 * δ ≤ 1) : ∃ β : ℝ, ∀ t, |t - β| ≤ δ → circleTurnPoint t ∈ I.compl := by
  obtain ⟨a₁, a₂, h₁, h₂, hl, rfl⟩ := hI
  refine ⟨(a₁ + a₂ + 1) / 2, fun t ht ↦ ?_⟩
  obtain ⟨ht₁, ht₂⟩ := abs_le.1 ht
  change _ ∈ ((ofTurnIoo a₁ a₂ h₁ h₂).compl : Set (OnePoint ℝ))
  rw [coe_compl]
  exact interior_maximal
    (disjoint_ofTurnIoo h₁ h₂ h₂ (by linarith) le_rfl le_rfl).symm.subset_compl_right
    (ofTurnIoo _ _ _ _).isOpen (mem_image_of_mem _ ⟨by linarith, by linarith⟩)

/-! ### The light cone -/

section gaps

variable {N : ℕ} [NeZero N] {y : Fin N → ℝ} {h : ℝ}

/-- Forward from the cut `0`. -/
private theorem sub_zero_le (hy : ∀ i, y i ≤ nextCut y i ∧ nextCut y i ≤ y i + h) (l : ℕ)
    (hl : l < N) : y 0 ≤ y ⟨l, hl⟩ ∧ y ⟨l, hl⟩ ≤ y 0 + l * h := by
  induction l with
  | zero => exact ⟨le_rfl, by simp [show (⟨0, hl⟩ : Fin N) = 0 from rfl]⟩
  | succ l ih =>
    have h₁ := ih (by omega)
    have h₂ := hy ⟨l, by omega⟩
    rw [nextCut, ite_eq_left (by exact hl),
      show (⟨l, _⟩ : Fin N) + 1 = ⟨l + 1, hl⟩ from Fin.ext (Fin.val_add_one_of_lt' hl)] at h₂
    push_cast
    exact ⟨h₁.1.trans h₂.1, by linarith [h₁.2, h₂.2]⟩

/-- Backward from the cut `0`. -/
private theorem zero_add_one_sub_le (hy : ∀ i, y i ≤ nextCut y i ∧ nextCut y i ≤ y i + h) (d : ℕ) :
    ∀ l : Fin N, l.val + d = N → y l ≤ y 0 + 1 ∧ y 0 + 1 ≤ y l + d * h := by
  induction d with
  | zero => exact fun l hl ↦ absurd l.isLt (by omega)
  | succ d ih =>
    intro l hl
    have h₂ := hy l
    push_cast
    by_cases hlN : l.val + 1 < N
    · have h₁ := ih (l + 1) (by rw [Fin.val_add_one_of_lt' hlN]; omega)
      rw [nextCut, ite_eq_left hlN] at h₂
      exact ⟨h₂.1.trans h₁.1, by linarith [h₁.2, h₂.2]⟩
    · rw [nextCut, ite_eq_right hlN] at h₂
      obtain rfl : d = 0 := by omega
      exact ⟨h₂.1, by simpa using h₂.2⟩

end gaps

namespace MovingVacuumData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-- **Light cone and jitter.** For equidistant reference cuts every allowed configuration has its
`6 * 2 ^ k` cuts on each side of the cut `0` within `63 / (10 m)` turns of every lift of that cut.
Auxiliary to `module: sector-exterior-comparison.codes`. -/
theorem exists_near_lift (hq : D.q = D.m) (hξ : ∀ i, D.ξ i = (i.val : ℝ) / D.m) {k : ℕ}
    {p : Fin (cutCount D.m k) → UnitAddCircle} (hp : cutLaw D.ξ (cutJitter D.q) k p ≠ 0) {s : ℝ}
    (hs : (s : UnitAddCircle) = p 0) {l : Fin (cutCount D.m k)}
    (hl : l.val < 6 * 2 ^ k ∨ cutCount D.m k ≤ l.val + 6 * 2 ^ k) :
    ∃ t : ℝ, (t : UnitAddCircle) = p l ∧ |t - s| ≤ 63 / (10 * D.m) := by
  have hm : (0 : ℝ) < D.m := by exact_mod_cast NeZero.pos D.m
  obtain ⟨y, hy, rfl, hgap⟩ :=
    exists_lift_of_cutLaw_ne_zero D.ξ_zero D.q_pos D.le_gap D.gap_lt k hp s hs
  -- All gaps are between `0` and `h`.
  set h : ℝ := 67 / (64 * D.m) / 2 ^ k with hh
  have hyh (i) : y i ≤ nextCut y i ∧ nextCut y i ≤ y i + h := by
    have hi : i.val / 2 ^ k < D.m := Nat.div_lt_of_lt_mul (by rw [← cutCount_eq]; exact i.isLt)
    have hg := abs_le.1 (hgap i ⟨_, hi⟩ rfl)
    rw [show D.ξ = fun i ↦ (i.val : ℝ) / D.m from funext hξ, nextCut_equidistant, hq] at hg
    have h₀ : 3 / (64 * (D.m : ℝ)) ≤ 1 / D.m := by
      rw [div_le_div_iff₀ (by positivity) hm]; linarith
    have h₁ : 1 / (D.m : ℝ) + 3 / (64 * D.m) = 67 / (64 * D.m) := by field_simp; norm_num
    refine ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right (by linarith [hg.1])
      (by positivity : (0 : ℝ) < 2 ^ k)), ?_⟩
    rw [← sub_le_iff_le_add', hh, le_div_iff₀ (by positivity), mul_comm]
    linarith [hg.2]
  have hh₀ : 0 ≤ h := by positivity
  have hbound {d : ℕ} (hd : d ≤ 6 * 2 ^ k) : d * h ≤ 63 / (10 * D.m) := by
    calc d * h ≤ (6 * 2 ^ k : ℕ) * h := by gcongr
      _ = 402 / 64 / D.m := by rw [hh]; push_cast; field_simp; norm_num
      _ ≤ 63 / 10 / D.m := div_le_div_of_nonneg_right (by norm_num) hm.le
      _ = _ := div_div _ _ _
  rcases hl with hl | hl
  · obtain ⟨h₁, h₂⟩ := sub_zero_le hyh l.val l.isLt
    exact ⟨y l, hy l, abs_le.2 ⟨by linarith [hbound hl.le, mul_nonneg l.val.cast_nonneg hh₀], by
      linarith [hbound hl.le]⟩⟩
  · obtain ⟨h₁, h₂⟩ := zero_add_one_sub_le hyh (cutCount D.m k - l.val) l (by omega)
    have := hbound (d := cutCount D.m k - l.val) (by omega)
    exact ⟨y l - 1, by simp [hy l], abs_le.2 ⟨by linarith, by linarith [abs_nonneg h]⟩⟩

/-- **Readability.** Let the turns within `13 / (2 m)` of `β` lie in the arc `K`. On every
sufficiently fine ring there is a run of bins with its arc compactly inside `K` that contains the
places of the `6 * 2 ^ k` cuts on each side of the cut `0`, for all stages, all grids and all
allowed configurations with the cut `0` within `1 / (10 m)` of `β`.
Auxiliary to `module: sector-exterior-comparison.codes`. -/
theorem eventually_exists_readable_run (hm : 18 ≤ D.m) (hq : D.q = D.m)
    (hξ : ∀ i, D.ξ i = (i.val : ℝ) / D.m) {K : ProperArc} {β : ℝ}
    (hβ : ∀ t, |t - β| ≤ 13 / (2 * D.m) → circleTurnPoint t ∈ K) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n),
      (cellArc n r j hr hrn).CompactlyInside K ∧
        ∀ {k g : ℕ} (x : Fin (cutCount D.m k) → ZMod n × Fin g),
          cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
          ‖gridPoint (x 0) - (β : UnitAddCircle)‖ < 1 / (10 * D.m) →
          ∀ l : Fin (cutCount D.m k), l.val < 6 * 2 ^ k ∨ cutCount D.m k ≤ l.val + 6 * 2 ^ k →
            (x l).1 ∈ cyclicArc n r j := by
  have hm₀ : (18 : ℝ) ≤ D.m := by exact_mod_cast hm
  have hm₁ : (0 : ℝ) < D.m := by linarith
  set δ : ℝ := 32 / (5 * D.m) with hδ
  have hδ₀ : 0 < δ := by positivity
  have hδ₁ : 2 * δ < 1 := by rw [hδ, ← mul_div_assoc, div_lt_one (by positivity)]; linarith
  have hδ₂ : δ ≤ 13 / (2 * D.m) := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hδ₃ : 63 / (10 * (D.m : ℝ)) + 1 / (10 * D.m) = δ := by rw [hδ]; field_simp; norm_num
  have hin : (ProperArc.ofTurnIoo (β - δ) (β + δ) (by linarith) (by linarith)).CompactlyInside
      K := by
    rw [ProperArc.CompactlyInside, ProperArc.closure_ofTurnIoo]
    rintro _ ⟨t, ht, rfl⟩
    exact hβ t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  filter_upwards [hin.eventually_exists_cellArc, eventually_gt_atTop 0] with n hn hn₀ _
  obtain ⟨j, r, hr, hrn, hrun, hfar⟩ := hn
  refine ⟨j, r, hr, hrn, hrun, fun {k g} x hx hxβ l hl ↦ ?_⟩
  -- The cut `0` has a lift near `β`.
  obtain ⟨d, hd, hdβ⟩ := UnitAddCircle.exists_lift_abs_eq (gridPoint (x 0) - (β : UnitAddCircle))
  have hs : ((β + d : ℝ) : UnitAddCircle) = gridPoint (x 0) := by
    rw [AddCircle.coe_add, hd, add_sub_cancel]
  obtain ⟨t, ht, hts⟩ := D.exists_near_lift hq hξ hx hs hl
  refine fst_mem_cyclicArc hr hrn ht (of_not_not fun hC ↦ ?_)
  have hn₁ : (0 : ℝ) < 2 / n := by positivity
  refine disjoint_left.1 (hfar t hC) ⟨t, ?_, rfl⟩ ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨h₁, h₂⟩ := abs_le.1 hts
  obtain ⟨h₃, h₄⟩ := abs_lt.1 (hdβ.trans_lt hxβ)
  exact ⟨by linarith, by linarith⟩

end MovingVacuumData

end CftAnyons
