/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleNet
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A run of bins between two arcs

If the arc `I` is compactly inside the arc `J`, then on every ring with sufficiently many bins there
is a run of bins whose arc is compactly inside `J` and contains `I` with a margin of two bins on
each side. -/

@[expose] public section

open Filter Set

namespace CftAnyons

/-! ### Turns -/

private theorem circleTurnPoint_add_int (t : ℝ) (q : ℤ) :
    circleTurnPoint (t + q) = circleTurnPoint t := by
  simpa using circleTurnPoint_periodic.int_mul q t

/-- Two turns over the same point differ by an integer. -/
private theorem exists_eq_add_int {s t : ℝ} (h : circleTurnPoint s = circleTurnPoint t) :
    ∃ m : ℤ, t = s + m := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico (one_pos : (0 : ℝ) < 1) t s
  rw [zsmul_eq_mul, mul_one] at hm
  have := circleTurnPoint_injOn_Ico s hm ⟨le_rfl, by linarith⟩
    ((circleTurnPoint_add_int t m).trans h.symm)
  exact ⟨-m, by push_cast; linarith⟩

/-- The arc of a run whose first bin is given by any integer. -/
private theorem coe_cellArc_intCast (n r : ℕ) [NeZero n] (i : ℤ) (hr : 0 < r) (hrn : r < n) :
    (cellArc n r (i : ZMod n) hr hrn : Set (OnePoint ℝ)) =
      circleTurnPoint '' Ioo ((i : ℝ) / n) (((i : ℝ) + r) / n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hv : (((i : ZMod n).val : ℕ) : ℝ) = (i : ℝ) - n * ((i / n : ℤ) : ℝ) := by
    have h : (((i : ZMod n).val : ℕ) : ℤ) = i - n * (i / n) := by
      rw [ZMod.val_intCast, Int.emod_def]
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
  have h₁ : (i : ℝ) / n = ((i : ZMod n).val : ℝ) / n + ((i / n : ℤ) : ℝ) := by
    rw [hv]; field_simp; ring
  have h₂ : ((i : ℝ) + r) / n = (((i : ZMod n).val + r : ℕ) : ℝ) / n + ((i / n : ℤ) : ℝ) := by
    rw [Nat.cast_add, hv]; field_simp; ring
  rw [h₁, h₂, ← image_add_const_Ioo, image_image]
  simp only [circleTurnPoint_add_int]
  rfl

/-! ### Two nested arcs in one coordinate -/

/-- Nested arcs have turn coordinates in one common turn. -/
private theorem exists_turns {I J : ProperArc} (h : I.CompactlyInside J) :
    ∃ a' a b b' : ℝ, a' < a ∧ a < b ∧ b < b' ∧ b' < a' + 1 ∧
      (I : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo a b ∧
        (J : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo a' b' := by
  obtain ⟨p, hp⟩ := J.property.2.2
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective p
  have hcJ : circleTurnPoint c ∉ closure (J : Set (OnePoint ℝ)) := by
    rwa [interior_compl] at hp
  obtain ⟨a', b', hca', -, hbc', hJ⟩ := J.turnArc_of_cut hcJ
  obtain ⟨a, b, hca, hab, hbc, hI⟩ := I.turnArc_of_cut (c := c) fun hc ↦ hcJ (subset_closure (h hc))
  have hsub : circleTurnPoint '' Icc a b ⊆ circleTurnPoint '' Ioo a' b' := by
    rw [← closure_turnPoint_image_Ioo hab, ← hI, ← hJ]
    exact h
  have hin {t : ℝ} (ht : t ∈ Icc a b) : t ∈ Ioo a' b' := by
    obtain ⟨s, hs, he⟩ := hsub (mem_image_of_mem _ ht)
    rwa [← circleTurnPoint_injOn_Ico c ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ he]
  exact ⟨a', a, b, b', (hin ⟨le_rfl, hab.le⟩).1, hab, (hin ⟨hab.le, le_rfl⟩).2, by linarith, hI, hJ⟩

/-- On a fine grid there are two grid points between nested intervals, with a margin of two steps to
the inner one. -/
private theorem eventually_exists_grid {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ l u : ℤ, a' < (l : ℝ) / n ∧ (l : ℝ) / n + 2 / n ≤ a ∧
      b + 2 / n ≤ (u : ℝ) / n ∧ (u : ℝ) / n < b' := by
  have hlim : Tendsto (fun n : ℕ ↦ (3 : ℝ) / n) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 3
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const (sub_pos.2 ha),
    hlim.eventually_lt_const (sub_pos.2 hb)] with n hn h3a h3b
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hn, ⌊(n : ℝ) * a⌋ - 2, ⌈(n : ℝ) * b⌉ + 2, ?_, ?_, ?_, ?_⟩
  · refine (show a' < a - 3 / n by linarith).trans ?_
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn₀]
    push_cast
    linarith [Int.lt_floor_add_one ((n : ℝ) * a)]
  · rw [← add_div, div_le_iff₀ hn₀]
    push_cast
    linarith [Int.floor_le ((n : ℝ) * a)]
  · rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hn₀]
    push_cast
    linarith [Int.le_ceil ((n : ℝ) * b)]
  · refine lt_trans ?_ (show b + 3 / n < b' by linarith)
    rw [← sub_lt_iff_lt_add, ← sub_div, div_lt_iff₀ hn₀]
    push_cast
    linarith [Int.ceil_lt_add_one ((n : ℝ) * b)]

/-- A turn off the arc from `l` to `u` has distance at least `δ` to an arc that lies in it with the
margin `δ`. -/
private theorem disjoint_image_of_notMem {l a b u δ t : ℝ} (hl : l + δ ≤ a) (hu : b + δ ≤ u)
    (ht : circleTurnPoint t ∉ circleTurnPoint '' Ioo l u) :
    Disjoint (circleTurnPoint '' Ioo a b) (circleTurnPoint '' Ioo (t - δ) (t + δ)) := by
  -- move `t` to the turn that ends with the outer arc
  obtain ⟨t', ht', he⟩ := circleTurnPoint_periodic.exists_mem_Ico one_pos t (u - 1)
  obtain ⟨m, rfl⟩ := exists_eq_add_int he.symm
  have htl : t' ≤ l := by
    by_contra! hlt
    exact ht (he ▸ mem_image_of_mem _ ⟨hlt, by linarith [ht'.2]⟩)
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', hss⟩
  obtain ⟨m', rfl⟩ := exists_eq_add_int hss.symm
  have h₁ : m' < m + 1 := by
    exact_mod_cast (by linarith [hs'.1, hs'.2, hs.1, hs.2, ht'.1, ht'.2] : (m' : ℝ) < m + 1)
  have h₂ : m - 1 < m' := by
    exact_mod_cast (by linarith [hs'.1, hs'.2, hs.1, hs.2, ht'.1, ht'.2] : (m : ℝ) - 1 < m')
  obtain rfl : m' = m := by omega
  linarith [hs'.2, hs.1]

/-! ### The run -/

/-- If `I` is compactly inside `J`, then on every ring with sufficiently many bins there is a run of
bins with its arc compactly inside `J`, such that every turn off that arc is at least two bins away
from `I`. `module: run-collar.exists` -/
theorem ProperArc.CompactlyInside.eventually_exists_cellArc {I J : ProperArc}
    (h : I.CompactlyInside J) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n),
      (cellArc n r j hr hrn).CompactlyInside J ∧
        ∀ t : ℝ, circleTurnPoint t ∉ cellArc n r j hr hrn →
          Disjoint (I : Set (OnePoint ℝ)) (circleTurnPoint '' Ioo (t - 2 / n) (t + 2 / n)) := by
  obtain ⟨a', a, b, b', ha, hab, hb, hb', hI, hJ⟩ := exists_turns h
  filter_upwards [eventually_exists_grid ha hb] with n ⟨hn, l, u, hl, hla, hub, hu⟩ _
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have h₂ : 0 < 2 / (n : ℝ) := by positivity
  have hlu : (l : ℝ) / n < u / n := by linarith
  have hlu' : l < u := by exact_mod_cast (div_lt_div_iff_of_pos_right hn₀).1 hlu
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = u - l := ⟨(u - l).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hr' : (l : ℝ) + r = u := by
    have : (r : ℝ) = u - l := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hr
    linarith
  have hrn : r < n := by
    have h₁ : ((u : ℝ) - l) / n < 1 := by rw [sub_div]; linarith
    rw [div_lt_one hn₀] at h₁
    exact_mod_cast (by linarith : (r : ℝ) < n)
  have hrun := coe_cellArc_intCast n r l (by omega) hrn
  rw [hr'] at hrun
  refine ⟨(l : ZMod n), r, by omega, hrn, ?_, fun t ht ↦ ?_⟩
  · rw [ProperArc.CompactlyInside, hrun, closure_turnPoint_image_Ioo hlu, hJ]
    exact image_mono fun s hs ↦ ⟨hl.trans_le hs.1, hs.2.trans_lt hu⟩
  · rw [hI]
    exact disjoint_image_of_notMem hla hub (by rwa [← hrun])

end CftAnyons
