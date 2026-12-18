/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Single components in finite Hilbert sums -/

@[expose] public section

open scoped InnerProductSpace

namespace PiLp

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]

omit [Fintype ι] [DecidableEq ι] in
/-- A component of a finite sum is the sum of the components. -/
@[simp]
theorem sum_apply {κ : Type*} (s : Finset κ) (x : κ → PiLp 2 F) (i : ι) :
    (∑ a ∈ s, x a) i = ∑ a ∈ s, x a i := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

omit [DecidableEq ι] in
/-- Two vectors whose supports are disjoint are orthogonal. -/
theorem inner_eq_zero_of_disjoint {x y : PiLp 2 F} (h : ∀ i, x i = 0 ∨ y i = 0) :
    ⟪x, y⟫_𝕜 = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases h i with h | h <;> simp [h]

omit [Fintype ι] in
/-- Scalars pull out of a single component. -/
theorem single_smul (i : ι) (c : 𝕜) (v : F i) : single 2 i (c • v) = c • single 2 i v := by
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [single_eq_of_ne _ h]

/-- Pairing with a vector supported at one index in the first slot reads that component. -/
theorem inner_single_left (i : ι) (v : F i) (x : PiLp 2 F) :
    ⟪single 2 i v, x⟫_𝕜 = ⟪v, x i⟫_𝕜 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hj
    simp [PiLp.single_eq_of_ne _ hj]
  · simp

/-- Pairing with a vector supported at one index in the second slot reads that component. -/
theorem inner_single_right (i : ι) (v : F i) (x : PiLp 2 F) :
    ⟪x, single 2 i v⟫_𝕜 = ⟪x i, v⟫_𝕜 := by
  rw [← inner_conj_symm, inner_single_left, inner_conj_symm]

/-- A sum of single components at distinct indices has the sum of their squared norms. -/
theorem norm_sq_sum_single {κ : Type*} (s : Finset κ) (t : κ → ι)
    (ht : Set.InjOn t (s : Set κ)) (v : ∀ a, F (t a)) :
    ‖∑ a ∈ s, single 2 (t a) (v a)‖ ^ 2 = ∑ a ∈ s, ‖v a‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  calc
    _ = ∑ i ∈ s.image t, ‖∑ a ∈ s, single 2 (t a) (v a) i‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hz : ∑ a ∈ s, single 2 (t a) (v a) i = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        have hne : i ≠ t a := fun h ↦ hi (Finset.mem_image.mpr ⟨a, ha, h.symm⟩)
        exact single_eq_of_ne _ hne _
      rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ = ∑ a ∈ s, ‖∑ b ∈ s, single 2 (t b) (v b) (t a)‖ ^ 2 := Finset.sum_image ht
    _ = ∑ a ∈ s, ‖v a‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_eq_single_of_mem a ha, single_eq_same]
      intro b hb hba
      exact single_eq_of_ne _ (fun h ↦ hba (ht hb ha h.symm)) _

omit [DecidableEq ι] in
/-- The sum of squared component norms over distinct indices is at most the total squared norm. -/
theorem sum_sq_component_le {κ : Type*} (s : Finset κ)
    (j : κ → ι) (hj : Set.InjOn j (s : Set κ)) (x : PiLp 2 F) :
    ∑ a ∈ s, ‖x (j a)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_image (f := fun i ↦ ‖x i‖ ^ 2) hj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

end PiLp
