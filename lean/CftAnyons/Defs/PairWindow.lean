/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CyclicArc
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Pair windows

Two neighbouring labels are treated by a gate on four bins that starts at an even bin. The pair
window of a bin `j` is the run of four bins from the first child bin of the parent of `j`. -/

@[expose] public section

namespace CftAnyons

/-- The bin `j'` lies in the arc of four bins that starts at `j` or `j - 1`, whichever is even.
`db: pair-window` -/
def InPairWindow {m : ℕ} [NeZero m] (j j' : ZMod m) : Prop :=
  j' ∈ cyclicArc m 4 ((2 * (j.val / 2) : ℕ) : ZMod m)

instance {m : ℕ} [NeZero m] (j j' : ZMod m) : Decidable (InPairWindow j j') :=
  inferInstanceAs (Decidable (j' ∈ cyclicArc m 4 ((2 * (j.val / 2) : ℕ) : ZMod m)))

/-- For two labels at related places `q`, `q'`, a normalised family of amplitudes for the place of
a new label. All three places lie in the pair window of the bin of `q`. `db: creation-rule` -/
structure IsCreationRule {m g : ℕ} [NeZero m] (near : ZMod m × Fin g → ZMod m × Fin g → Prop)
    (α : ZMod m × Fin g → ZMod m × Fin g → ZMod m × Fin g → ℂ) : Prop where
  /-- The second label lies in the pair window of the first. -/
  window : ∀ {q q'}, near q q' → InPairWindow q.1 q'.1
  /-- The amplitudes are normalised. -/
  sum_sq : ∀ {q q'}, near q q' → ∑ y, ‖α q q' y‖ ^ 2 = 1
  /-- The new label is created in the pair window of the first label. -/
  support : ∀ {q q' y}, near q q' → α q q' y ≠ 0 → InPairWindow q.1 y.1

/-- The window of bin `3` is `{2, 3, 4, 5}`. -/
example (j : ZMod 8) : InPairWindow 3 j ↔ j.val ∈ Finset.Icc 2 5 := by
  revert j; decide

/-- The new label may always be created at the place of the first one. -/
example {m g : ℕ} [NeZero m] : IsCreationRule (fun q q' : ZMod m × Fin g ↦ q = q')
    fun q _ y ↦ if y = q then 1 else 0 := by
  have h (j : ZMod m) : InPairWindow j j := by
    refine mem_cyclicArc.2 ⟨j.val % 2, by omega, ?_⟩
    rw [← Nat.cast_add, show 2 * (j.val / 2) + j.val % 2 = j.val by omega, ZMod.natCast_zmod_val]
  refine ⟨?_, fun _ ↦ ?_, ?_⟩
  · rintro q _ rfl
    exact h _
  · simp [apply_ite]
  · intro q q' y _ hy
    obtain rfl : y = q := by by_contra hn; exact hy (ite_eq_right hn)
    exact h _

private theorem val_natCast_of_lt {m c : ℕ} [NeZero m] (h : c < m) : ((c : ℕ) : ZMod m).val = c :=
  ZMod.val_natCast_of_lt h

/-- The starts `4 p + 2 r` of the runs of the layer `r`. -/
private def runStarts (m r : ℕ) : List (ZMod m) :=
  (List.range (m / 4)).map fun p ↦ ((4 * p + 2 * r : ℕ) : ZMod m)

variable {m : ℕ} [NeZero m]

/-- The runs start at the even bins. -/
private theorem mem_runStarts_append (hm : 4 ∣ m) {a : ZMod m} :
    a ∈ runStarts m 1 ++ runStarts m 0 ↔ a.val % 2 = 0 := by
  obtain ⟨d, rfl⟩ := hm
  have hd : 4 * d / 4 = d := by omega
  have ha := a.val_lt
  simp only [runStarts, hd, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> rw [val_natCast_of_lt (by omega)] <;> omega
  · intro h
    rcases (by omega : a.val % 4 = 2 ∨ a.val % 4 = 0) with h | h
    · exact .inl ⟨a.val / 4, by omega, by
        rw [show 4 * (a.val / 4) + 2 * 1 = a.val by omega, ZMod.natCast_zmod_val]⟩
    · exact .inr ⟨a.val / 4, by omega, by
        rw [show 4 * (a.val / 4) + 2 * 0 = a.val by omega, ZMod.natCast_zmod_val]⟩

/-- No run occurs twice. -/
private theorem nodup_runStarts_append (hm : 4 ∣ m) : (runStarts m 1 ++ runStarts m 0).Nodup := by
  obtain ⟨d, rfl⟩ := hm
  have hd : 4 * d / 4 = d := by omega
  have key (r r' p p' : ℕ) (hr : r < 2) (hr' : r' < 2) (hp : p < d) (hp' : p' < d)
      (h : ((4 * p + 2 * r : ℕ) : ZMod (4 * d)) = ((4 * p' + 2 * r' : ℕ) : ZMod (4 * d))) :
      r = r' ∧ p = p' := by
    have := congrArg ZMod.val h
    rw [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at this
    omega
  have h1 (r : ℕ) (hr : r < 2) : (runStarts (4 * d) r).Nodup := by
    rw [runStarts, hd]
    exact List.nodup_range.map_on fun p hp p' hp' h ↦
      (key r r p p' hr hr (List.mem_range.1 hp) (List.mem_range.1 hp') h).2
  refine (h1 1 one_lt_two).append (h1 0 two_pos) fun a h₁ h₀ ↦ ?_
  simp only [runStarts, hd, List.mem_map, List.mem_range] at h₁ h₀
  obtain ⟨p, hp, rfl⟩ := h₁
  obtain ⟨p', hp', h⟩ := h₀
  exact absurd (key 0 1 p' p two_pos one_lt_two hp' hp h).1 (by decide)

/-- The runs of one layer are pairwise disjoint. -/
private theorem pairwise_disjoint_runStarts (hm : 4 ∣ m) (r : ℕ) :
    (runStarts m r).Pairwise fun a a' ↦ Disjoint (cyclicArc m 4 a) (cyclicArc m 4 a') := by
  rw [runStarts, List.pairwise_map]
  refine List.nodup_range.imp_of_mem fun {p p'} hp hp' hne ↦ ?_
  rw [List.mem_range] at hp hp'
  have key (q : ℕ) (hq : q < m / 4) (j : ZMod m)
      (h : j ∈ cyclicArc m 4 ((4 * q + 2 * r : ℕ) : ZMod m)) :
      (j - ((2 * r : ℕ) : ZMod m)).val / 4 = q := by
    obtain ⟨u, hu, rfl⟩ := mem_cyclicArc.1 h
    have : ((4 * q + 2 * r : ℕ) : ZMod m) + (u : ZMod m) - ((2 * r : ℕ) : ZMod m) =
        ((4 * q + u : ℕ) : ZMod m) := by push_cast; ring
    rw [this, val_natCast_of_lt (by omega)]
    omega
  exact Finset.disjoint_left.2 fun j h h' ↦ hne ((key p hp j h).symm.trans (key p' hp' j h'))

/-- The runs of four bins from the even bins form two layers of pairwise disjoint runs, and every
even bin starts exactly one of them. -/
theorem exists_layers_cyclicArc_four (hm : 4 ∣ m) : ∃ L₀ L₁ : List (ZMod m),
    L₀.Pairwise (fun a a' ↦ Disjoint (cyclicArc m 4 a) (cyclicArc m 4 a')) ∧
      L₁.Pairwise (fun a a' ↦ Disjoint (cyclicArc m 4 a) (cyclicArc m 4 a')) ∧
      (L₁ ++ L₀).Nodup ∧ ∀ a, a ∈ L₁ ++ L₀ ↔ a.val % 2 = 0 :=
  ⟨runStarts m 0, runStarts m 1, pairwise_disjoint_runStarts hm 0, pairwise_disjoint_runStarts hm 1,
    nodup_runStarts_append hm, fun _ ↦ mem_runStarts_append hm⟩

/-- The first two bins of a run from an even bin contain the bin `j` exactly if the run is the pair
window of `j`. -/
theorem mem_cyclicArc_two_iff (hm : 4 ∣ m) {a j : ZMod m} (ha : a.val % 2 = 0) :
    j ∈ cyclicArc m 2 a ↔ a = ((2 * (j.val / 2) : ℕ) : ZMod m) := by
  have hj := j.val_lt
  have ha' := a.val_lt
  have hval (r : ℕ) (hr : r < 2) : (a + (r : ZMod m)).val = a.val + r := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_add]
    exact val_natCast_of_lt (by omega)
  rw [mem_cyclicArc]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [hval r hr, show 2 * ((a.val + r) / 2) = a.val by omega, ZMod.natCast_zmod_val]
  · intro h
    have h' := congrArg ZMod.val h
    rw [val_natCast_of_lt (by omega)] at h'
    refine ⟨j.val % 2, by omega, ZMod.val_injective m ?_⟩
    rw [hval _ (by omega)]
    omega

end CftAnyons
