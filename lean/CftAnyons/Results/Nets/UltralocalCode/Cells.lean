/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.UltralocalNet
import CftAnyons.Results.Nets.ArcProjectionRules

/-!
# The projections of the cells of a ring

The projections of the `n` cells of a ring are the translates of the projection of the first cell.
They are pairwise orthogonal with sum one, and the first cell of a ring is the sum of the first two
cells of the ring with twice as many cells.
-/

@[expose] public section

open Set

namespace CftAnyons

/-! ### Translations of the turn -/

namespace IsTurnTranslation

variable {u : ℝ → unitary (TurnL2 →L[ℂ] TurnL2)}

/-- The translations of the turn are a unitary group of period one that moves the projections of the
arcs. -/
private theorem rules (hu : IsTurnTranslation u) :
    (∀ x y, u (x + y) = u x * u y) ∧ u 1 = 1 ∧
      ∀ (x : ℝ) (I : ProperArc),
        (u x : TurnL2 →L[ℂ] TurnL2) * arcProjection I * star (u x : TurnL2 →L[ℂ] TurnL2) =
          arcProjection (mobiusRot (2 * Real.pi * x) • I) := by
  obtain ⟨v, hv, -, hadd, h₁, -, hP⟩ := exists_isTurnTranslation
  obtain rfl : u = v := by
    funext x
    apply Subtype.ext
    ext1 f
    exact MeasureTheory.Lp.ext ((hu x f).trans (hv x f).symm)
  exact ⟨hadd, h₁, hP⟩

/-- Translations add. `module: ultralocal-code.exists` -/
theorem add_apply (hu : IsTurnTranslation u) (x y : ℝ) (f : TurnL2) :
    (u (x + y) : TurnL2 →L[ℂ] TurnL2) f =
      (u x : TurnL2 →L[ℂ] TurnL2) ((u y : TurnL2 →L[ℂ] TurnL2) f) := by
  rw [hu.rules.1]
  rfl

/-- The translation by a full turn is the identity. `module: ultralocal-code.exists` -/
theorem one_eq (hu : IsTurnTranslation u) : u 1 = 1 := hu.rules.2.1

/-- The projection of a cell is a translate of the projection of the first cell.
`module: ultralocal-code.exists` -/
theorem arcProjection_cell (hu : IsTurnTranslation u) {n : ℕ} [NeZero n] (hn : 1 < n)
    (i : ZMod n) : arcProjection (cellArc n 1 i one_pos hn) =
      (u (i.val / n) : TurnL2 →L[ℂ] TurnL2) * arcProjection (cellArc n 1 0 one_pos hn) *
        star (u (i.val / n) : TurnL2 →L[ℂ] TurnL2) := by
  rw [hu.rules.2.2, cellArc, cellArc, ProperArc.mobiusRot_smul_ofTurnIoo]
  congr 1
  apply ProperArc.ext
  simp only [ProperArc.coe_ofTurnIoo, ZMod.val_zero]
  congr 2 <;> push_cast <;> ring

end IsTurnTranslation

/-! ### Cells -/

/-- The projection of an arc is the sum of the projections of the two parts at a cut. -/
private theorem arcProjection_ofTurnIoo_add {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hb : b < a + 1) : arcProjection (.ofTurnIoo a b (hac.trans hcb) hb) =
      arcProjection (.ofTurnIoo a c hac (hcb.trans hb)) +
        arcProjection (.ofTurnIoo c b hcb (by linarith)) := by
  have hinj : InjOn circleTurnPoint (Ioo a b) := (circleTurnPoint_injOn_Ico a).mono
    (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right hb.le))
  have h₁ : Ioo a c ⊆ Ioo a b := Ioo_subset_Ioo_right hcb.le
  have h₂ : Ioo c b ⊆ Ioo a b := Ioo_subset_Ioo_left hac.le
  have hs : Ioo a b \ {c} = Ioo a c ∪ Ioo c b := by
    ext t
    simp only [mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨⟨h, h'⟩, hne⟩
      rcases lt_or_gt_of_ne hne with h'' | h''
      exacts [.inl ⟨h, h''⟩, .inr ⟨h'', h'⟩]
    · rintro (h | h)
      exacts [⟨⟨h.1, h.2.trans hcb⟩, h.2.ne⟩, ⟨⟨hac.trans h.1, h.2⟩, h.1.ne'⟩]
  rw [arcProjection_of_diff_singleton (I₁ := .ofTurnIoo a c hac (hcb.trans hb))
    (I₂ := .ofTurnIoo c b hcb (by linarith)) (p := circleTurnPoint c),
    arcProjection_mul_of_disjoint, sub_zero]
  · simp only [ProperArc.coe_ofTurnIoo]
    rw [disjoint_iff_inter_eq_empty, ← hinj.image_inter h₁ h₂, image_eq_empty,
      ← disjoint_iff_inter_eq_empty]
    exact disjoint_left.2 fun t h h' ↦ (h.2.trans h'.1).false
  · simp only [ProperArc.coe_ofTurnIoo]
    rw [← image_union, ← hs, hinj.image_sdiff_subset (singleton_subset_iff.2 ⟨hac, hcb⟩),
      image_singleton]

variable {n : ℕ} [NeZero n]

/-- The arc of a run is disjoint from the cells off the run. `module: ultralocal-code.exists` -/
theorem disjoint_cellArc (hn : 1 < n) {r : ℕ} (hr : 0 < r) (hrn : r < n) {i j : ZMod n}
    (h : i ∉ cyclicArc n r j) : Disjoint (cellArc n 1 i one_pos hn : Set (OnePoint ℝ))
      (cellArc n r j hr hrn : Set (OnePoint ℝ)) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast one_pos.trans hn
  have hbin (k : ZMod n) :
      Ico ((k.val : ℝ) / n) (((k.val + 1 : ℕ) : ℝ) / n) ⊆ Ico 0 (0 + 1) := by
    refine Ico_subset_Ico (by positivity) ?_
    rw [zero_add, div_le_one hn₀]
    exact_mod_cast k.val_lt
  rw [disjoint_left]
  intro q hq hq'
  rw [coe_cellArc_eq_interior] at hq'
  obtain ⟨k, hk, t', ht', he⟩ := mem_iUnion₂.1 (interior_subset hq')
  obtain ⟨t, ht, rfl⟩ := hq
  have ht := Ioo_subset_Ico_self ht
  obtain rfl := circleTurnPoint_injOn_Ico 0 (hbin k ht') (hbin i ht) he
  have h₁ := (div_lt_div_iff_of_pos_right hn₀).1 (ht.1.trans_lt ht'.2)
  have h₂ := (div_lt_div_iff_of_pos_right hn₀).1 (ht'.1.trans_lt ht.2)
  norm_cast at h₁ h₂
  exact h (ZMod.val_injective n (by omega : i.val = k.val) ▸ hk)

/-- The projections of the cells are pairwise orthogonal. `module: ultralocal-code.exists` -/
theorem arcProjection_cell_mul (hn : 1 < n) {i j : ZMod n} (h : i ≠ j) :
    arcProjection (cellArc n 1 i one_pos hn) * arcProjection (cellArc n 1 j one_pos hn) = 0 :=
  arcProjection_mul_of_disjoint (disjoint_cellArc hn one_pos hn (by simpa using h.symm))

/-- The projection of a run from the first cell is the sum of the projections of its cells. -/
private theorem arcProjection_run (hn : 1 < n) {r : ℕ} (hr : 1 ≤ r) : ∀ hrn : r < n,
    arcProjection (cellArc n r 0 hr hrn) =
      ∑ i ∈ Finset.range r, arcProjection (cellArc n 1 i one_pos hn) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast one_pos.trans hn
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    intro hrn
    have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
    have hrn' : ((r : ℝ) + 1) / n < 1 := (div_lt_one hn₀).2 (by exact_mod_cast hrn)
    rw [Finset.sum_range_succ, ← ih (by omega)]
    convert arcProjection_ofTurnIoo_add (a := 0) (c := r / n) (b := (r + 1) / n) (by positivity)
      (by gcongr; linarith) (by linarith) using 3 <;> apply ProperArc.ext <;>
      simp [cellArc, ZMod.val_natCast_of_lt (by omega : r < n)]

/-- The projections of all cells add up to one. `module: ultralocal-code.exists` -/
theorem sum_arcProjection_cell (hn : 1 < n) :
    ∑ i : Fin n, arcProjection (cellArc n 1 (i : ℕ) one_pos hn) = 1 := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast one_pos.trans hn
  have hc : (cellArc n (n - 1) 0 (by omega) (by omega)).compl =
      cellArc n 1 ((n - 1 : ℕ) : ZMod n) one_pos hn := by
    have hv : ((n - 1 : ℕ) : ZMod n).val = n - 1 := ZMod.val_natCast_of_lt (by omega)
    have h₁ : (((n - 1 : ℕ) : ℝ) + 1) / n = 1 := by
      rw [Nat.cast_sub hn.le, Nat.cast_one, sub_add_cancel, div_self hn₀.ne']
    have h₂ : ((n - 1 : ℕ) : ℝ) / n < 1 := by
      rw [div_lt_one hn₀]
      exact_mod_cast Nat.sub_lt (by omega) one_pos
    apply ProperArc.ext
    rw [ProperArc.coe_compl, interior_compl, closure_cellArc, cellArc, ProperArc.coe_ofTurnIoo,
      hv, ZMod.val_zero, zero_add, Nat.cast_add, Nat.cast_one, h₁, Nat.cast_zero, zero_div]
    ext q
    constructor
    · intro hq
      obtain ⟨s, rfl⟩ := circleTurnPoint_surjective q
      obtain ⟨t, ht, hst⟩ := circleTurnPoint_periodic.exists_mem_Ico one_pos s 0
      rw [hst] at hq ⊢
      exact ⟨t, ⟨not_le.1 fun h ↦ hq ⟨t, ⟨ht.1, h⟩, rfl⟩, by simpa using ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
      have := circleTurnPoint_injOn_Ico 0 ⟨hs.1, by linarith [hs.2]⟩
        ⟨(by positivity : (0 : ℝ) ≤ _).trans ht.1.le, by linarith [ht.2]⟩ hst
      exact absurd (this ▸ hs.2) (not_le.2 ht.1)
  rw [Fin.sum_univ_eq_sum_range fun i ↦ arcProjection (cellArc n 1 (i : ZMod n) one_pos hn),
    show Finset.range n = Finset.range (n - 1 + 1) by rw [Nat.sub_add_cancel hn.le],
    Finset.sum_range_succ, ← arcProjection_run hn (by omega) (by omega), ← hc, arcProjection_compl,
    add_sub_cancel]

/-- The first cell of a ring is the sum of the first two cells of the ring with twice as many cells.
`module: ultralocal-code.exists` -/
theorem arcProjection_cell_eq_add (hn : 1 < n) {m : ℕ} [NeZero m] (hm : m = 2 * n) (h : 1 < m) :
    arcProjection (cellArc n 1 0 one_pos hn) =
      arcProjection (cellArc m 1 0 one_pos h) + arcProjection (cellArc m 1 1 one_pos h) := by
  subst hm
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast one_pos.trans hn
  have h₁ : (1 : ZMod (2 * n)).val = 1 := ZMod.val_one'' (by omega)
  have h₃ : 2 / (2 * (n : ℝ)) = (n : ℝ)⁻¹ := by field_simp
  have h₂ : 1 / (n : ℝ) < 1 := (div_lt_one hn₀).2 (by exact_mod_cast hn)
  convert arcProjection_ofTurnIoo_add (a := 0) (c := 1 / (2 * n)) (b := 1 / n) (by positivity)
    (by gcongr; linarith) (by linarith) using 3 <;> apply ProperArc.ext <;>
    simp [cellArc, h₁, h₃, one_add_one_eq_two]

end CftAnyons
