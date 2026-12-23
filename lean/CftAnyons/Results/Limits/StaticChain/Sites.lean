/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic

/-!
# The sites of a ring in groups

The ring of `n * R` sites consists of `n` groups of `R` sites. The site `i` of the group `k` has the
representative `k.val * R + i`.
-/

public section

namespace CftAnyons

variable {n R : ℕ} [NeZero n]

/-- The representative of a site. Auxiliary to `module: static-chain.main`. -/
theorem val_groupSite (k : ZMod n) {i : ℕ} (hi : i < R) :
    ((k.val * R + i : ℕ) : ZMod (n * R)).val = k.val * R + i := by
  refine ZMod.val_natCast_of_lt ?_
  have hk := k.val_lt
  calc k.val * R + i < k.val * R + R := by omega
    _ = (k.val + 1) * R := (Nat.succ_mul _ _).symm
    _ ≤ n * R := Nat.mul_le_mul_right R hk

/-- A site determines its group and its place there. Auxiliary to `module: static-chain.main`. -/
theorem groupSite_injective {k l : ZMod n} {i j : ℕ} (hi : i < R) (hj : j < R)
    (h : ((k.val * R + i : ℕ) : ZMod (n * R)) = ((l.val * R + j : ℕ) : ZMod (n * R))) :
    k = l ∧ i = j := by
  have h1 := congrArg ZMod.val h
  rw [val_groupSite k hi, val_groupSite l hj] at h1
  have h2 : k.val = l.val := by
    have h3 := congrArg (· / R) h1
    simpa [Nat.add_div_of_dvd_right, Nat.div_eq_of_lt, hi, hj, (by omega : 0 < R)] using h3
  exact ⟨ZMod.val_injective n h2, by rw [h2] at h1; omega⟩

omit [NeZero n] in
/-- Every site belongs to a group. Auxiliary to `module: static-chain.main`. -/
theorem exists_groupSite [NeZero (n * R)] (j : ZMod (n * R)) :
    ∃ (k : ZMod n) (i : ℕ), i < R ∧ ((k.val * R + i : ℕ) : ZMod (n * R)) = j := by
  have hR : 0 < R := Nat.pos_of_ne_zero fun h ↦ NeZero.ne (n * R) (by simp [h])
  refine ⟨((j.val / R : ℕ) : ZMod n), j.val % R, Nat.mod_lt _ hR, ?_⟩
  have h : j.val / R < n := Nat.div_lt_of_lt_mul (j.val_lt.trans_eq (mul_comm n R))
  rw [ZMod.val_natCast_of_lt h, Nat.div_add_mod', ZMod.natCast_zmod_val]

/-- The site after the last one of a group is the first one of the next group, also across the seam.
Auxiliary to `module: static-chain.main`. -/
theorem groupSite_succ_group (k : ZMod n) :
    ((k.val * R + R : ℕ) : ZMod (n * R)) = (((k + 1).val * R + 0 : ℕ) : ZMod (n * R)) := by
  rw [ZMod.natCast_eq_natCast_iff, add_zero, ← Nat.succ_mul]
  refine Nat.ModEq.mul_right' R ?_
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

/-- A sum over all sites is a sum over the groups and the places.
Auxiliary to `module: static-chain.main`. -/
theorem sum_groupSite {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j : Fin (n * R), f j.val = ∑ k : ZMod n, ∑ i ∈ Finset.range R, f (k.val * R + i) := by
  have h (g : ℕ → M) : ∑ k : ZMod n, g k.val = ∑ k : Fin n, g k.val := by
    rw [Fin.sum_univ_eq_sum_range]
    exact Finset.sum_nbij' ZMod.val (fun i ↦ (i : ZMod n))
      (fun k _ ↦ Finset.mem_range.2 k.val_lt) (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ ZMod.natCast_zmod_val k)
      (fun i hi ↦ ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)) fun _ _ ↦ rfl
  rw [h fun k ↦ ∑ i ∈ Finset.range R, f (k * R + i), ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range fun i ↦ f (k * R + i)]
  exact Finset.sum_congr rfl fun i _ ↦ by 
    rw [finProdFinEquiv_apply_val, mul_comm R, add_comm]

end CftAnyons
