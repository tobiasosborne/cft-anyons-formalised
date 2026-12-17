/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LiftData
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

/-!
# Generating sites with a vacancy

Module `generating-site-reduction`. A least-cost admissible site is an indicator of a set of
central simples. Its cost is bounded below by the least weight of a generating set of non-unit
labels, plus the cost of the unit.
-/

@[expose] public section

namespace CftAnyons.FusionRing.LiftData

open Finset

universe v

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R]
variable {F : FusionRing ι R} (L : LiftData.{v} F)

/-- The set of all labels generates. -/
private theorem generates_univ : F.Generates univ :=
  fun _ _ hsub ↦ univ_subset_iff.1 hsub

/-- Removing the unit from a generating set leaves a generating set. -/
private theorem generates_erase_unit {S : Finset ι} (hS : F.Generates S) :
    F.Generates (S.erase F.unit) :=
  fun T hT hsub ↦ hS T hT <| (insert_eq_of_mem hT.1) ▸ subset_insert_iff.2 hsub

/-- The support of a site is the union of the supports of the central simples present in it.
`module: generating-site-reduction.support_only` -/
theorem supp_under (n : L.κ → ℕ) :
    F.supp (L.under n) = (univ.filter fun σ ↦ 0 < n σ).biUnion fun σ ↦
      F.supp (L.under (Pi.single σ 1)) := by
  ext a
  simp [repr_under, -Nat.cast_sum, Nat.pos_iff_ne_zero]

/-- If all labels occur under central simples, the site with one copy of each central simple is
admissible and has full support. `module: generating-site-reduction.existence` -/
theorem admissible_one (h : ∀ a, ∃ σ, 0 < L.mult σ a) :
    L.Admissible (fun _ ↦ 1) ∧ F.supp (L.under fun _ ↦ 1) = univ := by
  have hs : F.supp (L.under fun _ ↦ 1) = univ := by
    refine eq_univ_iff_forall.2 fun a ↦ ?_
    rw [supp_under]
    simpa [mem_supp_under_single, -mem_supp] using h a
  exact ⟨⟨le_rfl, hs ▸ generates_univ⟩, hs⟩

/-- The cost of a site is the sum of the costs of its central simples. -/
private theorem cost_under (d : R →+* ℝ) (n : L.κ → ℕ) :
    d (L.under n) = ∑ σ, (n σ : ℝ) * d (L.under (Pi.single σ 1)) := by
  rw [under_eq_sum, map_sum]
  exact sum_congr rfl fun σ _ ↦ by rw [map_nsmul, nsmul_eq_mul]

/-- An indicator site is admissible exactly when its set contains the central unit and its
underlying support generates. Its cost is the sum of its simple costs.
`module: generating-site-reduction.indicator` -/
theorem admissible_indicator_iff (S : Finset L.κ) :
    (L.Admissible (fun σ ↦ if σ ∈ S then 1 else 0) ↔ L.one ∈ S ∧
      F.Generates (S.biUnion fun σ ↦ F.supp (L.under (Pi.single σ 1)))) ∧
    ∀ d : R →+* ℝ, d (L.under fun σ ↦ if σ ∈ S then 1 else 0) =
      ∑ σ ∈ S, d (L.under (Pi.single σ 1)) := by
  have hfilter : (univ.filter fun σ ↦ 0 < (if σ ∈ S then 1 else 0 : ℕ)) = S := by
    ext σ
    by_cases h : σ ∈ S <;> simp [h]
  refine ⟨?_, fun d ↦ by rw [cost_under]; simp⟩
  rw [Admissible, supp_under, hfilter]
  by_cases h : L.one ∈ S <;> simp [h]

variable {d : R →+* ℝ}

/-- Every central simple has positive cost. -/
private theorem cost_under_single_pos (hd : F.IsFPDim d) (σ : L.κ) :
    0 < d (L.under (Pi.single σ 1)) := by
  obtain ⟨a, ha⟩ := L.exists_pos σ
  rw [L.under_single]
  simp only [map_sum, map_nsmul]
  simp only [nsmul_eq_mul]
  exact sum_pos' (fun b _ ↦ mul_nonneg (Nat.cast_nonneg _) (hd b).le)
    ⟨a, mem_univ a, mul_pos (by exact_mod_cast ha) (hd a)⟩

/-- The indicator of the central simples present in a site is below the site. -/
private theorem indicator_le (n : L.κ → ℕ) (σ : L.κ) :
    (if σ ∈ univ.filter (fun τ ↦ 0 < n τ) then 1 else 0) ≤ n σ := by
  split_ifs with h
  · exact (mem_filter.1 h).2
  · exact Nat.zero_le _

/-- The indicator of the central simples present in an admissible site is admissible. -/
private theorem admissible_support_indicator {n : L.κ → ℕ} (hn : L.Admissible n) :
    L.one ∈ univ.filter (fun σ ↦ 0 < n σ) ∧
    L.Admissible (fun σ ↦ if σ ∈ univ.filter (fun τ ↦ 0 < n τ) then 1 else 0) := by
  have hone : L.one ∈ univ.filter (fun σ ↦ 0 < n σ) :=
    mem_filter.2 ⟨mem_univ _, hn.1⟩
  exact ⟨hone, (L.admissible_indicator_iff _).1.2 ⟨hone, L.supp_under n ▸ hn.2⟩⟩

/-- Every admissible site of least Frobenius–Perron cost is the indicator of a set containing
the central unit. `module: generating-site-reduction.reduction` -/
theorem eq_indicator_of_isMin {n₀ : L.κ → ℕ} (hd : F.IsFPDim d)
    (hmin : ∀ n, L.Admissible n → d (L.under n₀) ≤ d (L.under n)) (hn₀ : L.Admissible n₀) :
    ∃ S : Finset L.κ, L.one ∈ S ∧ n₀ = fun σ ↦ if σ ∈ S then 1 else 0 := by
  let S := univ.filter fun σ ↦ 0 < n₀ σ
  obtain ⟨hone, hadm⟩ := L.admissible_support_indicator hn₀
  refine ⟨S, hone, funext fun σ ↦ ?_⟩
  have hle := L.indicator_le n₀ σ
  by_contra hne
  have hlt : (if σ ∈ S then 1 else 0 : ℕ) < n₀ σ := lt_of_le_of_ne hle (Ne.symm hne)
  have hc := hmin _ hadm
  rw [L.cost_under, L.cost_under] at hc
  refine (not_lt_of_ge hc) (sum_lt_sum (fun τ _ ↦ ?_) ⟨σ, mem_univ σ, ?_⟩)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast L.indicator_le n₀ τ)
      (L.cost_under_single_pos hd τ).le
  · exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (L.cost_under_single_pos hd σ)

/-- If an admissible site exists, an admissible indicator site attains the least cost.
`module: generating-site-reduction.minimum` -/
theorem exists_min_indicator (hd : F.IsFPDim d) (h : ∃ n, L.Admissible n) :
    ∃ S : Finset L.κ, L.one ∈ S ∧ L.Admissible (fun σ ↦ if σ ∈ S then 1 else 0) ∧
      ∀ n, L.Admissible n → ∑ σ ∈ S, d (L.under (Pi.single σ 1)) ≤ d (L.under n) := by
  classical
  let family := univ.filter fun S : Finset L.κ ↦
    L.one ∈ S ∧ L.Admissible (fun σ ↦ if σ ∈ S then 1 else 0)
  have hmem {n : L.κ → ℕ} (hn : L.Admissible n) : univ.filter (fun σ ↦ 0 < n σ) ∈ family :=
    mem_filter.2 ⟨mem_univ _, L.admissible_support_indicator hn⟩
  obtain ⟨n₀, hn₀⟩ := h
  obtain ⟨S, hS, hmin⟩ := family.exists_min_image (fun S ↦ ∑ σ ∈ S, d (L.under (Pi.single σ 1)))
    ⟨_, hmem hn₀⟩
  obtain ⟨hone, hadm⟩ := (mem_filter.1 hS).2
  refine ⟨S, hone, hadm, fun n hn ↦ (hmin _ (hmem hn)).trans ?_⟩
  rw [← (L.admissible_indicator_iff (univ.filter fun σ ↦ 0 < n σ)).2 d,
    L.cost_under, L.cost_under]
  exact sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_right
    (by exact_mod_cast L.indicator_le n σ) (L.cost_under_single_pos hd σ).le

/-- The non-unit labels of an admissible site generate, and its cost bounds their weight plus one.
`module: generating-site-reduction.lower_bound` -/
theorem one_add_le {n : L.κ → ℕ} (hd : F.IsFPDim d) (hn : L.Admissible n) :
    F.Generates ((F.supp (L.under n)).erase F.unit) ∧
      1 + ∑ a ∈ (F.supp (L.under n)).erase F.unit, d (F.basis a) ≤ d (L.under n) := by
  have hnonneg := L.isNonneg_under n
  have hunit : 0 < F.basis.repr (L.under n) F.unit := by
    rw [L.repr_under, Int.natCast_pos]
    exact Finset.sum_pos_iff.2 ⟨L.one, mem_univ _, by
      simpa [L.mult_one] using (show 0 < n L.one from hn.1)⟩
  have hunitmem : F.unit ∈ F.supp (L.under n) := mem_supp.2 hunit.ne'
  refine ⟨generates_erase_unit hn.2, ?_⟩
  calc
    _ = ∑ a ∈ F.supp (L.under n), d (F.basis a) := by
      rw [← add_sum_erase _ _ hunitmem, F.basis_unit, map_one]
    _ ≤ ∑ a ∈ F.supp (L.under n), (F.basis.repr (L.under n) a : ℝ) * d (F.basis a) := by
      refine sum_le_sum fun a ha ↦ le_mul_of_one_le_left (hd a).le ?_
      exact_mod_cast Int.add_one_le_of_lt ((hnonneg a).lt_of_ne' (mem_supp.1 ha))
    _ ≤ ∑ a, (F.basis.repr (L.under n) a : ℝ) * d (F.basis a) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ ↦
        mul_nonneg (by exact_mod_cast hnonneg a) (hd a).le
    _ = d (L.under n) := by
      conv_rhs => rw [← F.basis.sum_repr (L.under n)]
      simp only [map_sum, map_zsmul]
      simp only [zsmul_eq_mul]

/-- The least weight of a generating set of non-unit labels exists. Every admissible site's cost
bounds this weight plus one. `module: generating-site-reduction.weight_bound` -/
theorem exists_min_weight_one_add_le (hd : F.IsFPDim d) :
    ∃ A : Finset ι, F.unit ∉ A ∧ F.Generates A ∧
      (∀ B : Finset ι, F.unit ∉ B → F.Generates B →
        ∑ a ∈ A, d (F.basis a) ≤ ∑ a ∈ B, d (F.basis a)) ∧
      ∀ n, L.Admissible n → 1 + ∑ a ∈ A, d (F.basis a) ≤ d (L.under n) := by
  classical
  let family := univ.filter fun A : Finset ι ↦ F.unit ∉ A ∧ F.Generates A
  have hmem {A : Finset ι} (hu : F.unit ∉ A) (hg : F.Generates A) : A ∈ family :=
    mem_filter.2 ⟨mem_univ _, hu, hg⟩
  obtain ⟨A, hA, hmin⟩ := family.exists_min_image (fun A ↦ ∑ a ∈ A, d (F.basis a))
    ⟨univ.erase F.unit, hmem (notMem_erase _ _) (generates_erase_unit generates_univ)⟩
  obtain ⟨hu, hgen⟩ := (mem_filter.1 hA).2
  refine ⟨A, hu, hgen, fun B huB hgB ↦ hmin B (hmem huB hgB), fun n hn ↦ ?_⟩
  obtain ⟨hnGen, hnCost⟩ := L.one_add_le hd hn
  exact (add_le_add_right (hmin _ (hmem (notMem_erase _ _) hnGen)) 1).trans hnCost

end CftAnyons.FusionRing.LiftData
