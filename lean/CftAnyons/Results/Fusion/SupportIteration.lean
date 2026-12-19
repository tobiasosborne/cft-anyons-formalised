/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.FPDimUnique

/-!
# Supports of powers in a fusion ring

Module `support-iteration`. For a nonnegative element containing the unit, the supports of
its powers are increasing. Their union is a fusion subset in the presence of a
Frobenius–Perron dimension.
-/

@[expose] public section

namespace CftAnyons.FusionRing

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R]
variable {F : FusionRing ι R} {X Y Z : R} {d : R →+* ℝ}

private theorem supp_one : F.supp (1 : R) = {F.unit} := by
  rw [← F.basis_unit, supp_basis]

private theorem isNonneg_pow (hY : F.IsNonneg Y) (n : ℕ) : F.IsNonneg (Y ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← F.basis_unit]; exact F.isNonneg_basis _
  | succ n ih => rw [pow_succ]; exact ih.mul hY

private theorem mem_supp_mul (hX : F.IsNonneg X) (hZ : F.IsNonneg Z) {w : ι} :
    w ∈ F.supp (X * Z) ↔ ∃ a ∈ F.supp X, ∃ c ∈ F.supp Z, 0 < F.N a c w := by
  let term (a c : ι) := F.basis.repr X a * F.basis.repr Z c * (F.N a c w : ℤ)
  have hterm (a c : ι) : 0 ≤ term a c :=
    mul_nonneg (mul_nonneg (hX a) (hZ c)) (Int.natCast_nonneg _)
  rw [mem_supp, ← (hX.mul hZ w).lt_iff_ne', F.repr_mul]
  change (0 < ∑ a, ∑ c, term a c) ↔ _
  rw [sum_pos_iff_of_nonneg (fun a _ ↦ sum_nonneg fun c _ ↦ hterm a c)]
  simp_rw [sum_pos_iff_of_nonneg (fun c _ ↦ hterm _ c), mem_univ, true_and, mem_supp]
  constructor
  · rintro ⟨a, c, h⟩
    have hmul := pos_of_mul_pos_left h (Int.natCast_nonneg (F.N a c w))
    exact ⟨a, (pos_of_mul_pos_left hmul (hZ c)).ne', c,
      (pos_of_mul_pos_right hmul (hX a)).ne',
      Int.natCast_pos.mp (pos_of_mul_pos_right h (mul_nonneg (hX a) (hZ c)))⟩
  · rintro ⟨a, ha, c, hc, h⟩
    exact ⟨a, c, mul_pos (mul_pos ((hX a).lt_of_ne' ha) ((hZ c).lt_of_ne' hc))
      (Int.natCast_pos.mpr h)⟩

open scoped Classical in
/-- The next support is obtained by fusing the current support with the support of `Y`.
It contains the current support when `Y` contains the unit. `module: support-iteration.step` -/
theorem supp_pow_succ (hY : F.IsNonneg Y) (hunit : 1 ≤ F.basis.repr Y F.unit) (n : ℕ) :
    F.supp (Y ^ (n + 1)) =
      univ.filter (fun w ↦ ∃ a ∈ F.supp (Y ^ n), ∃ c ∈ F.supp Y, 0 < F.N a c w) ∧
    F.supp (Y ^ n) ⊆ F.supp (Y ^ (n + 1)) := by
  rw [pow_succ]
  refine ⟨?_, fun w hw ↦ (mem_supp_mul (isNonneg_pow hY n) hY).2 ?_⟩
  · ext w
    simp only [mem_filter, mem_univ, true_and, mem_supp_mul (isNonneg_pow hY n) hY]
  · exact ⟨w, hw, F.unit, mem_supp.2 (zero_lt_one.trans_le hunit).ne',
      by simp [N_unit_right]⟩

private theorem monotone_supp_pow (hY : F.IsNonneg Y) (hunit : 1 ≤ F.basis.repr Y F.unit) :
    Monotone fun n : ℕ ↦ F.supp (Y ^ n) :=
  monotone_nat_of_le_succ fun n ↦ (supp_pow_succ hY hunit n).2

/-- Once two consecutive supports agree, every later support agrees with them.
`module: support-iteration.stable` -/
theorem supp_pow_eq_of_succ_eq (hY : F.IsNonneg Y) (hunit : 1 ≤ F.basis.repr Y F.unit)
    {n : ℕ} (h : F.supp (Y ^ (n + 1)) = F.supp (Y ^ n)) :
    ∀ m ≥ n, F.supp (Y ^ m) = F.supp (Y ^ n) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [(supp_pow_succ hY hunit m).1, ih, ← (supp_pow_succ hY hunit n).1, h]

/-- If the supports ever contain all labels, they do so at exponent
`max 1 (Fintype.card ι - 1)`. `module: support-iteration.bound` -/
theorem supp_pow_card_sub_one (hY : F.IsNonneg Y) (hunit : 1 ≤ F.basis.repr Y F.unit)
    (h : ∃ n : ℕ, F.supp (Y ^ n) = univ) :
    F.supp (Y ^ max 1 (Fintype.card ι - 1)) = univ := by
  let b := Nat.find h
  have hb : F.supp (Y ^ b) = univ := Nat.find_spec h
  have hgrow (j : ℕ) (hj : j < b) : F.supp (Y ^ j) ⊂ F.supp (Y ^ (j + 1)) := by
    refine (ssubset_iff_subset_ne).2 ⟨(supp_pow_succ hY hunit j).2, ?_⟩
    intro heq
    have hstable := supp_pow_eq_of_succ_eq hY hunit heq.symm b hj.le
    exact Nat.find_min h hj (hstable.symm.trans hb)
  have hcard (j : ℕ) (hj : j ≤ b) : j + 1 ≤ (F.supp (Y ^ j)).card := by
    induction j with
    | zero => simp [supp_one]
    | succ j ih =>
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hj)).trans_lt
        (card_lt_card (hgrow j (Nat.lt_of_succ_le hj))))
  have hbcard := hcard b le_rfl
  rw [hb, card_univ] at hbcard
  have hle : b ≤ Fintype.card ι - 1 := by omega
  exact univ_subset_iff.1 (hb ▸ monotone_supp_pow hY hunit (hle.trans (le_max_right _ _)))

private theorem dual_mem_of_mul_closed (hd : F.IsFPDim d) {S : Finset ι}
    (hu : F.unit ∈ S)
    (hmul : ∀ a ∈ S, ∀ c ∈ S, F.supp (F.basis a * F.basis c) ⊆ S)
    {s : ι} (hs : s ∈ S) : F.dual s ∈ S := by
  let dim (a : ι) := d (F.basis a)
  let weight (a b : ι) := (F.N s a b : ℝ) * dim a * dim b
  have hdim (a b : ι) : ∑ c, (F.N a b c : ℝ) * dim c = dim a * dim b := by
    simp only [dim, ← nsmul_eq_mul, ← map_nsmul, ← map_sum, ← F.basis_mul_basis, map_mul]
  have hrow (a : ι) (ha : a ∈ S) :
      ∑ b ∈ S, weight a b = dim s * (dim a * dim a) := by
    have hrestrict : ∑ b ∈ S, (F.N s a b : ℝ) * dim b = ∑ b, (F.N s a b : ℝ) * dim b := by
      refine sum_subset (subset_univ _) fun b _ hb ↦ ?_
      have hzero : F.N s a b = 0 := by
        by_contra hne
        exact hb (hmul s hs a ha (mem_supp_basis_mul_basis.2 hne))
      simp [hzero]
    calc
      _ = (∑ b ∈ S, (F.N s a b : ℝ) * dim b) * dim a := by
        rw [sum_mul]
        exact sum_congr rfl fun b _ ↦ mul_right_comm _ _ _
      _ = _ := by rw [hrestrict, hdim, mul_assoc]
  have hcol (b : ι) : ∑ a, weight a b = dim s * (dim b * dim b) := by
    have hdual : dim (F.dual s) = dim s := hd.apply_dual s
    simp_rw [weight, F.N_eq_N_dual_left s, ← sum_mul, hdim, hdual, mul_assoc]
  have htotal : ∑ b ∈ S, ∑ a ∈ S, weight a b = ∑ b ∈ S, ∑ a, weight a b := by
    rw [sum_comm]
    exact (sum_congr rfl fun a ha ↦ hrow a ha).trans (sum_congr rfl fun b _ ↦ hcol b).symm
  have hsplit (b : ι) :
      (∑ a ∈ univ \ S, weight a b) + ∑ a ∈ S, weight a b = ∑ a, weight a b :=
    sum_sdiff (subset_univ S)
  have hzero : ∑ b ∈ S, ∑ a ∈ univ \ S, weight a b = 0 := by
    have h := sum_congr (s₁ := S) rfl fun b _ ↦ hsplit b
    rwa [sum_add_distrib, ← htotal, add_eq_right] at h
  have hnonneg (a b : ι) : 0 ≤ weight a b :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hd a).le) (hd b).le
  by_contra h
  have hpos : 0 < ∑ b ∈ S, ∑ a ∈ univ \ S, weight a b := by
    refine sum_pos' (fun b _ ↦ sum_nonneg fun a _ ↦ hnonneg a b) ⟨F.unit, hu, ?_⟩
    refine sum_pos' (fun a _ ↦ hnonneg a F.unit) ⟨F.dual s, mem_sdiff.2 ⟨mem_univ _, h⟩, ?_⟩
    have hN : F.N s (F.dual s) F.unit = 1 := by simp [N_unit]
    change 0 < (F.N s (F.dual s) F.unit : ℝ) * dim (F.dual s) * dim F.unit
    rw [hN, Nat.cast_one, one_mul]
    exact mul_pos (hd _) (hd _)
  exact hpos.ne' hzero

open scoped Classical in
/-- The union of the supports of the powers is a fusion subset.
`module: support-iteration.closure` -/
theorem isFusionSubset_iUnion_supp_pow (hd : F.IsFPDim d) (hY : F.IsNonneg Y)
    (_hunit : 1 ≤ F.basis.repr Y F.unit) :
    F.IsFusionSubset (univ.filter fun w ↦ ∃ n : ℕ, w ∈ F.supp (Y ^ n)) := by
  let S := univ.filter fun w ↦ ∃ n : ℕ, w ∈ F.supp (Y ^ n)
  have hu : F.unit ∈ S := mem_filter.2 ⟨mem_univ _, 0, by simp [supp_one]⟩
  have hmul (a : ι) (ha : a ∈ S) (c : ι) (hc : c ∈ S) :
      F.supp (F.basis a * F.basis c) ⊆ S := by
    obtain ⟨p, hp⟩ := (mem_filter.1 ha).2
    obtain ⟨q, hq⟩ := (mem_filter.1 hc).2
    intro w hw
    refine mem_filter.2 ⟨mem_univ _, p + q, ?_⟩
    rw [pow_add]
    exact (mem_supp_mul (isNonneg_pow hY p) (isNonneg_pow hY q)).2
      ⟨a, hp, c, hq, Nat.pos_of_ne_zero (mem_supp_basis_mul_basis.1 hw)⟩
  exact ⟨hu, fun _ ↦ dual_mem_of_mul_closed hd hu hmul, hmul⟩

/-- Some power has full support exactly when the support of `Y` generates.
`module: support-iteration.generates_iff` -/
theorem exists_supp_pow_eq_univ_iff (hd : F.IsFPDim d) (hY : F.IsNonneg Y)
    (hunit : 1 ≤ F.basis.repr Y F.unit) :
    (∃ n : ℕ, F.supp (Y ^ n) = univ) ↔ F.Generates (F.supp Y) := by
  classical
  constructor
  · rintro ⟨n, hn⟩ T hT hsub
    have hpow (m : ℕ) : F.supp (Y ^ m) ⊆ T := by
      induction m with
      | zero => simpa [supp_one] using hT.1
      | succ m ih =>
        rw [(supp_pow_succ hY hunit m).1]
        intro w hw
        obtain ⟨a, ha, c, hc, hN⟩ := (mem_filter.1 hw).2
        exact hT.2.2 a (ih ha) c (hsub hc) (mem_supp_basis_mul_basis.2 hN.ne')
    exact univ_subset_iff.1 (hn ▸ hpow n)
  · intro hgen
    let S := univ.filter fun w ↦ ∃ n : ℕ, w ∈ F.supp (Y ^ n)
    have hfull : S = univ := hgen S (isFusionSubset_iUnion_supp_pow hd hY hunit) (by
      intro w hw
      exact mem_filter.2 ⟨mem_univ _, 1, by simpa using hw⟩)
    have hex (w : ι) : ∃ n : ℕ, w ∈ F.supp (Y ^ n) := by
      have hw : w ∈ S := hfull.symm ▸ mem_univ w
      exact (mem_filter.1 hw).2
    choose n hn using hex
    refine ⟨univ.sup n, eq_univ_iff_forall.2 fun w ↦ ?_⟩
    exact monotone_supp_pow hY hunit (le_sup (mem_univ w)) (hn w)

end CftAnyons.FusionRing
