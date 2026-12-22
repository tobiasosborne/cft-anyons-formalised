/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Results.Nets.ArcLifts

/-! # The bins of a ring outside a proper arc -/

public section

open Set Topology

namespace CftAnyons

/-- An open interval of turns whose points lie in the arc from turn `a` to turn `b` lies, up to a
whole number of turns, between `a` and `b`. -/
private theorem exists_int_Ioo_subset {a b s t : ℝ} (hb : b < a + 1) (hst : s < t)
    (h : circleTurnPoint '' Ioo s t ⊆ circleTurnPoint '' Ioo a b) :
    ∃ i : ℤ, a + i ≤ s ∧ t ≤ b + i := by
  have hcov : Ioo s t ⊆ ⋃ i : ℤ, Ioo (a + i) (b + i) := fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := h (mem_image_of_mem _ hx)
    obtain ⟨i, rfl⟩ := exists_int_of_circleTurnPoint_eq hyx.symm
    exact mem_iUnion.2 ⟨i, by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hst
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
  refine ⟨i, (Ioo_subset_Ioo_iff hst).1 ?_⟩
  -- The other translates form an open set that is disjoint from this one.
  refine isPreconnected_Ioo.subset_left_of_subset_union isOpen_Ioo
    (isOpen_iUnion fun k : ℤ ↦ isOpen_iUnion fun _ : k ≠ i ↦
      (isOpen_Ioo : IsOpen (Ioo (a + k) (b + k)))) ?_ (fun y hy ↦ ?_) ⟨x, hx, hi⟩
  · refine disjoint_left.2 fun y hy hy' ↦ ?_
    obtain ⟨k, hk, hy'⟩ := mem_iUnion₂.1 hy'
    have h₁ : (k : ℝ) < i + 1 := by linarith [hy.2, hy'.1]
    have h₂ : (i : ℝ) < k + 1 := by linarith [hy.1, hy'.2]
    have h₁' : k < i + 1 := by exact_mod_cast h₁
    have h₂' : i < k + 1 := by exact_mod_cast h₂
    omega
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hy)
    by_cases hki : k = i
    · exact Or.inl (hki ▸ hk)
    · exact Or.inr (mem_iUnion₂.2 ⟨k, hki, hk⟩)

/-- For a proper arc `I` and every large ring there is one run of bins, at least a fixed fraction of
the ring, that contains every run whose arc lies in the complementary arc, and whose complementary
run covers `I`. `module: exterior-run.exists` -/
theorem ProperArc.exists_exterior_run (I : ProperArc) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∃ (j : ℤ) (r : ℕ) (_ : 0 < r) (_ : r < n), c * n ≤ r ∧
        (∀ (r' : ℕ) (j' : ZMod n) (hr' : 0 < r') (hrn' : r' < n),
          cellArc n r' j' hr' hrn' ≤ I.compl → cyclicArc n r' j' ⊆ cyclicArc n r (j : ZMod n)) ∧
        ∃ (h : 0 < n - r) (h' : n - r < n), I ≤ cellArc n (n - r) ((j + r : ℤ) : ZMod n) h h' := by
  obtain ⟨a, b, hab, hb, hI⟩ := I.compl.exists_eq_ofTurnIoo
  have hL : 0 < b - a := sub_pos.2 hab
  obtain ⟨N, hN⟩ := exists_nat_ge (4 / (b - a))
  refine ⟨(b - a) / 2, N, by positivity, fun n _ hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hn4 : 4 ≤ n * (b - a) := (div_le_iff₀ hL).1 (hN.trans (by exact_mod_cast hn))
  have hj := Int.ceil_lt_add_one (n * a)
  have hj' := Int.le_ceil (n * a)
  have hf := Int.lt_floor_add_one (n * b)
  have hf' := Int.floor_le (n * b)
  set j := ⌈(n : ℝ) * a⌉
  have hjr : (0 : ℝ) < (⌊(n : ℝ) * b⌋ - j : ℤ) := by push_cast; nlinarith
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.cast_pos.1 hjr).le
  have hr' : (r : ℝ) = ⌊(n : ℝ) * b⌋ - j := by exact_mod_cast hr.symm
  have hrpos : 0 < r := by rw [hr] at hjr; exact_mod_cast hjr
  have hrn : r < n := by
    have : (r : ℝ) < n := by nlinarith
    exact_mod_cast this
  refine ⟨j, r, hrpos, hrn, by nlinarith, fun r' j' h₀ h₁ hle x hx ↦ ?_,
    Nat.sub_pos_of_lt hrn, Nat.sub_lt (NeZero.pos n) hrpos, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := mem_cyclicArc.1 hx
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective j'
    have hm' : (m : ℝ) + 1 ≤ r' := by exact_mod_cast hm
    -- The open bin `z + m` lies in the complementary arc.
    have hsub : circleTurnPoint '' Ioo (((z : ℝ) + m) / n) (((z : ℝ) + m + 1) / n) ⊆
        circleTurnPoint '' Ioo a b := by
      have h : (cellArc n r' (z : ZMod n) h₀ h₁ : Set (OnePoint ℝ)) ⊆ I.compl := hle
      rw [hI, ProperArc.coe_ofTurnIoo, coe_cellArc_intCast'] at h
      refine (image_mono (Ioo_subset_Ioo ?_ ?_)).trans h
      · gcongr
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      · gcongr ?_ / _
        linarith
    obtain ⟨i, hi, hi'⟩ := exists_int_Ioo_subset hb
      (div_lt_div_of_pos_right (lt_add_one _) hn0) hsub
    rw [le_div_iff₀ hn0] at hi
    rw [div_le_iff₀ hn0] at hi'
    have h₂ : j ≤ z + m - i * n := Int.ceil_le.2 (by push_cast; linarith)
    have h₃ : z + m - i * n + 1 ≤ ⌊(n : ℝ) * b⌋ := Int.le_floor.2 (by push_cast; linarith)
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h₂)
    refine mem_cyclicArc.2 ⟨q, by omega, ?_⟩
    have hq' : j + q = z + m - i * n := by omega
    simpa using congrArg (Int.cast : ℤ → ZMod n) hq'
  · change (I : Set (OnePoint ℝ)) ⊆ _
    rw [coe_cellArc_intCast']
    intro p hp
    obtain ⟨t', rfl⟩ := circleTurnPoint_surjective p
    obtain ⟨t, ht, htt⟩ := circleTurnPoint_periodic.exists_mem_Ico one_pos t' b
    rw [htt] at hp ⊢
    have hcl : circleTurnPoint t ∉ circleTurnPoint '' Icc a b := by
      rw [← ProperArc.closure_ofTurnIoo a b hab hb, ← hI]
      exact disjoint_left.1 (I.disjoint_compl.closure_right I.isOpen) hp
    have hbt : b < t := lt_of_le_of_ne ht.1 fun h ↦ hcl ⟨t, ⟨by linarith, h.ge⟩, rfl⟩
    have hta : t < a + 1 := by
      by_contra! h
      refine hcl ⟨t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
      simpa using (circleTurnPoint_periodic (t - 1)).symm
    refine mem_image_of_mem _ ⟨(div_lt_iff₀ hn0).2 ?_, (lt_div_iff₀ hn0).2 ?_⟩
    · push_cast
      nlinarith
    · rw [Nat.cast_sub hrn.le]
      push_cast
      nlinarith

end CftAnyons
