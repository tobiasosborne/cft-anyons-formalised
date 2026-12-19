/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.ValMinAbs

/-! # Least-absolute-residue distance on a cyclic group -/

@[expose] public section

namespace ZMod

variable {M : ℕ}

local notation "δ(" r "," s ")" => Int.natAbs (ZMod.valMinAbs ((r : ZMod M) - s))

/-- The least-absolute-residue distance satisfies the triangle inequality. -/
theorem natAbs_valMinAbs_sub_triangle (x y z : ZMod M) : δ(x,z) ≤ δ(x,y) + δ(y,z) := by
  simpa only [sub_add_sub_cancel] using
    (ZMod.natAbs_valMinAbs_add_le (x - y) (y - z)).trans (Int.natAbs_add_le _ _)

/-- The least-absolute-residue distance is symmetric. -/
theorem natAbs_valMinAbs_sub_comm (x y : ZMod M) : δ(x,y) = δ(y,x) := by
  rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]

/-- A ball of radius `m` in the cyclic distance has at most `2 * m + 1` sites. -/
theorem card_filter_natAbs_valMinAbs_sub_le [NeZero M] (r : ZMod M) (m : ℕ) :
    (Finset.univ.filter fun v ↦ δ(v,r) ≤ m).card ≤ 2 * m + 1 := by
  let f (z : ℤ) : ZMod M := z + r
  let s := Finset.Icc (-(m : ℤ)) m
  have hs : Finset.univ.filter (fun v ↦ δ(v,r) ≤ m) ⊆ s.image f := by
    intro v hv
    have h : δ(v,r) ≤ m := (Finset.mem_filter.mp hv).2
    exact Finset.mem_image.mpr ⟨(v - r).valMinAbs, by simp only [s, Finset.mem_Icc]; omega,
      by simp [f]⟩
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  omega

end ZMod
