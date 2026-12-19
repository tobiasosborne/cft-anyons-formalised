/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.KaplanskyDensity.SelfAdjoint

/-! # Kaplansky density for columns -/

@[expose] public section

open scoped InnerProductSpace
open ContinuousLinearMap

namespace CftAnyons.StarSubalgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝓑" => H →L[ℂ] H
local notation "𝓗(" ι ")" => PiLp 2 (fun _ : ι ↦ H)

private def insert (i : ι) : H →L[ℂ] 𝓗(ι) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : ι ↦ H) i)

private def entry (C : 𝓗(ι) →L[ℂ] 𝓗(ι)) (i j : ι) : 𝓑 :=
  (PiLp.proj (𝕜 := ℂ) 2 _ i).comp (C.comp (insert j))

omit [Fintype ι] in
@[simp] private theorem insert_apply (i j : ι) (v : H) :
    insert i v j = if j = i then v else 0 := by
  change PiLp.single 2 (β := fun _ : ι ↦ H) i v j = _
  exact PiLp.single_apply 2 H i v j

omit [Fintype ι] in
private theorem insert_same (i : ι) (v : H) : insert i v i = v := by simp

private theorem sum_insert (v : 𝓗(ι)) : ∑ j : ι, insert j (v j) = v := by
  apply PiLp.ext
  intro i
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) i) (∑ j, insert j (v j)) = v i
  simp [map_sum, PiLp.proj_apply]

private theorem apply_eq_sum_entry (C : 𝓗(ι) →L[ℂ] 𝓗(ι)) (v : 𝓗(ι)) (i : ι) :
    C v i = ∑ j, entry C i j (v j) := by
  conv_lhs => rw [← sum_insert v, map_sum]
  exact map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) i) _ _

private theorem entry_mul (C D : 𝓗(ι) →L[ℂ] 𝓗(ι)) (i j : ι) :
    entry (C * D) i j = ∑ l, entry C i l * entry D l j := by
  ext1 v
  change C (D (insert j v)) i = _
  rw [apply_eq_sum_entry]
  simp only [sum_apply, mul_apply_eq_comp]
  rfl

variable [CompleteSpace H]

private theorem adjoint_insert (i : ι) :
    (insert i (H := H)).adjoint = PiLp.proj (𝕜 := ℂ) 2 _ i := by
  ext1 v
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right, PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp [insert_apply]
  · intro j _ hj
    simp [insert_apply, hj]
  · simp

private theorem entry_star (C : 𝓗(ι) →L[ℂ] 𝓗(ι)) (i j : ι) :
    entry (star C) i j = star (entry C j i) := by
  simp only [entry, star_eq_adjoint, adjoint_comp, ← adjoint_insert, adjoint_adjoint, comp_assoc]

private def amplified (A : StarSubalgebra ℂ 𝓑) : StarSubalgebra ℂ (𝓗(ι) →L[ℂ] 𝓗(ι)) where
  carrier := {C | ∀ i j, entry C i j ∈ A}
  mul_mem' {C D} hC hD i j := by
    rw [entry_mul]
    exact sum_mem fun l _ ↦ mul_mem (hC i l) (hD l j)
  one_mem' i j := by
    by_cases h : i = j
    · convert one_mem A using 1
      ext1 v
      change insert j v i = _
      simp [h]
    · convert zero_mem A using 1
      ext1 v
      change insert j v i = _
      simp [h]
  add_mem' hC hD i j := add_mem (hC i j) (hD i j)
  zero_mem' _ _ := zero_mem A
  algebraMap_mem' c i j := by
    change entry (c • (1 : 𝓗(ι) →L[ℂ] 𝓗(ι))) i j ∈ A
    by_cases h : i = j
    · rw [show entry (c • (1 : 𝓗(ι) →L[ℂ] 𝓗(ι))) i j = c • (1 : 𝓑) by
        ext1 v
        change c • insert j v i = c • v
        simp [h]]
      exact A.toSubalgebra.smul_mem (one_mem A) c
    · convert zero_mem A using 1
      ext1 v
      change c • insert j v i = 0
      simp [h]
  star_mem' hC i j := by rw [entry_star]; exact star_mem (hC j i)

private theorem isClosed_amplified (A : StarSubalgebra ℂ 𝓑) (hA : IsClosed (A : Set 𝓑)) :
    IsClosed (amplified (ι := ι) A : Set (𝓗(ι) →L[ℂ] 𝓗(ι))) := by
  have h : (amplified (ι := ι) A : Set (𝓗(ι) →L[ℂ] 𝓗(ι))) =
      ⋂ i : ι, ⋂ j : ι, (fun C ↦ entry C i j) ⁻¹' (A : Set 𝓑) := by
    ext C
    change (∀ i j, entry C i j ∈ A) ↔ _
    simp
  rw [h]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ hA.preimage ?_
  change Continuous (fun C : 𝓗(ι) →L[ℂ] 𝓗(ι) ↦
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) i).comp (C.comp (insert j)))
  fun_prop

private theorem insert_comp_mem_amplified (A : StarSubalgebra ℂ 𝓑) (a : 𝓑)
    (ha : a ∈ A) (i j : ι) :
    (insert i).comp (a.comp (PiLp.proj (𝕜 := ℂ) 2 _ j)) ∈ amplified A := by
  intro l m
  by_cases h₁ : l = i <;> by_cases h₂ : j = m
  · convert ha using 1
    ext1 v
    change insert i (a (insert m v j)) l = a v
    simp [h₁, h₂]
  all_goals
    convert zero_mem A using 1
    ext1 v
    change insert i (a (insert m v j)) l = 0
    simp [h₁, h₂]

private theorem mem_bicommutant_amplified (A : StarSubalgebra ℂ 𝓑)
    (W : 𝓗(ι) →L[ℂ] 𝓗(ι))
    (hW : ∀ i j, entry W i j ∈ Set.centralizer (Set.centralizer (A : Set 𝓑)))
    (base : ι) :
    W ∈ Set.centralizer (Set.centralizer (↑(amplified (ι := ι) A) : Set (𝓗(ι) →L[ℂ] 𝓗(ι)))) := by
  intro C hC
  let d := entry C base base
  have hd : d ∈ Set.centralizer (A : Set 𝓑) := by
    intro a ha
    ext1 v
    have hh := DFunLike.congr_fun
      (hC _ (insert_comp_mem_amplified A a ha base base)) (insert base v)
    have h := congrArg (fun w : 𝓗(ι) ↦ w base) hh
    change insert base (a (d v)) base = C (insert base (a (insert base v base))) base at h
    rw [insert_same, insert_same] at h
    exact h
  have hCinsert (j : ι) (v : H) : C (insert j v) = insert j (d v) := by
    have h := DFunLike.congr_fun
      (hC _ (insert_comp_mem_amplified A 1 (one_mem A) j base)) (insert base v)
    change insert j ((1 : 𝓑) (d v)) = C (insert j ((1 : 𝓑) (insert base v base))) at h
    simpa only [one_apply_eq_self, insert_same] using h.symm
  have hCd (v : 𝓗(ι)) (i : ι) : C v i = d (v i) := by
    conv_lhs => rw [← sum_insert v, map_sum]
    change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) i) (∑ j, C (insert j (v j))) = _
    simp [map_sum, PiLp.proj_apply, hCinsert]
  ext1 v
  apply PiLp.ext
  intro i
  change C (W v) i = W (C v) i
  rw [hCd, apply_eq_sum_entry W v, apply_eq_sum_entry W (C v), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hCd]
  exact DFunLike.congr_fun (hW i j d hd) (v j)

private def column {k : ℕ} (e : Fin k → 𝓑) : H →L[ℂ] 𝓗(Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi e)

private theorem column_gram {k : ℕ} (e : Fin k → 𝓑) :
    (column e).adjoint.comp (column e) = ∑ i, star (e i) * e i := by
  ext1 v
  apply ext_inner_left ℂ
  intro w
  rw [comp_apply, adjoint_inner_right, PiLp.inner_apply, sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (adjoint_inner_right (e i) _ _).symm

private theorem column_bound {k : ℕ} (e : Fin k → 𝓑) :
    (∀ v, ‖column e v‖ ≤ ‖v‖) ↔ ∑ i, star (e i) * e i ≤ 1 := by
  rw [norm_map_le_norm_iff_le, column_gram]
  rfl

private def tail {k : ℕ} : 𝓗(Fin (k + 1)) →L[ℂ] 𝓗(Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin k ↦ PiLp.proj (𝕜 := ℂ) 2 _ i.succ)

omit [CompleteSpace H] in
private theorem norm_sq_tail {k : ℕ} (v : 𝓗(Fin (k + 1))) :
    ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖tail v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 _ v, PiLp.norm_sq_eq_of_L2 _ (tail v), Fin.sum_univ_succ]
  rfl

private noncomputable def dilation {k : ℕ} (e : Fin k → 𝓑) : 𝓗(Fin (k + 1)) →L[ℂ] 𝓗(Fin (k + 1)) :=
  let L := tail.adjoint.comp ((column e).comp (PiLp.proj (𝕜 := ℂ) 2 _ 0))
  L + star L

private theorem dilation_coords {k : ℕ} (e : Fin k → 𝓑) (v : 𝓗(Fin (k + 1))) :
    dilation e v 0 = (column e).adjoint (tail v) ∧
      ∀ i : Fin k, dilation e v i.succ = e i (v 0) := by
  have htail (w : 𝓗(Fin k)) : tail.adjoint w 0 = 0 ∧
      ∀ i : Fin k, tail.adjoint w i.succ = w i := by
    have h (i : Fin (k + 1)) : (tail.adjoint w) i = (tail.comp (insert i)).adjoint w := by
      rw [adjoint_comp, adjoint_insert]
      rfl
    have hz : tail.comp (insert (0 : Fin (k + 1))) = (0 : H →L[ℂ] 𝓗(Fin k)) := by
      ext1 x
      apply PiLp.ext
      intro i
      change insert 0 x i.succ = 0
      simp
    have hs (i : Fin k) : tail.comp (insert i.succ) = insert i (H := H) := by
      ext1 x
      apply PiLp.ext
      intro j
      change insert i.succ x j.succ = insert i x j
      simp
    exact ⟨by rw [h, hz, map_zero, zero_apply], fun i ↦ by rw [h, hs, adjoint_insert]; rfl⟩
  have hstar : star (tail.adjoint.comp ((column e).comp (PiLp.proj (𝕜 := ℂ) 2 _ 0))) =
      (insert 0).comp ((column e).adjoint.comp tail) := by
    simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint, ← adjoint_insert, comp_assoc]
  unfold dilation
  dsimp only
  simp only [hstar, add_apply, PiLp.add_apply, comp_apply, PiLp.proj_apply]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [(htail (column e (v 0))).1, insert_apply]
    simp
  · rw [(htail (column e (v 0))).2 i, insert_apply]
    simp
    rfl

private theorem dilation_entry {k : ℕ} (e : Fin k → 𝓑) (hsa : ∀ i, IsSelfAdjoint (e i)) :
    ∀ i j, entry (dilation e) i j ∈ ({0} ∪ Set.range e : Set 𝓑) := by
  have hself : IsSelfAdjoint (dilation e) := by simp [dilation, isSelfAdjoint_iff, add_comm]
  have hs (i : Fin k) (j : Fin (k + 1)) :
      entry (dilation e) i.succ j = if j = 0 then e i else 0 := by
    ext1 v
    change dilation e (insert j v) i.succ = _
    rw [(dilation_coords e (insert j v)).2, insert_apply]
    by_cases h : j = 0 <;> simp [h, eq_comm]
  intro i j
  refine Fin.cases ?_ (fun u ↦ ?_) i
  · refine Fin.cases ?_ (fun u ↦ ?_) j
    · left
      apply Set.mem_singleton_iff.mpr
      ext1 v
      change dilation e (insert 0 v) 0 = 0
      rw [(dilation_coords e (insert 0 v)).1]
      rw [show tail (insert (0 : Fin (k + 1)) v) = 0 by
        apply PiLp.ext
        intro u
        change insert 0 v u.succ = 0
        simp, map_zero]
    · right
      rw [← hself.star_eq, entry_star, hs]
      simp only [↓reduceIte, (hsa u).star_eq]
      exact Set.mem_range_self u
  · rw [hs]
    split
    · exact Or.inr (Set.mem_range_self u)
    · exact Or.inl rfl

private theorem norm_dilation_le_one {k : ℕ} (e : Fin k → 𝓑)
    (hsa : ∀ i, IsSelfAdjoint (e i)) (hsum : ∑ i, e i * e i ≤ 1) :
    ‖dilation e‖ ≤ 1 := by
  have hev := (column_bound e).mpr (by simpa only [(hsa _).star_eq] using hsum)
  have hV : ‖column e‖ ≤ 1 := (column e).opNorm_le_bound zero_le_one fun v ↦ by
    simpa only [one_mul] using hev v
  have hVa : ‖(column e).adjoint‖ ≤ 1 := by simpa using hV
  let W := dilation e
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_tail (W v), norm_sq_tail v, (dilation_coords e v).1]
  have ht : tail (W v) = column e (v 0) :=
    PiLp.ext fun i ↦ (dilation_coords e v).2 i
  rw [ht, add_comm]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hev _) _)
    (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa using (column e).adjoint.le_of_opNorm_le hVa (tail v)) _)

private theorem dilation_mem_bicommutant {k : ℕ} (A : StarSubalgebra ℂ 𝓑)
    (e : Fin k → 𝓑) (he : ∀ i, e i ∈ Set.centralizer (Set.centralizer (A : Set 𝓑)))
    (hsa : ∀ i, IsSelfAdjoint (e i)) :
    dilation e ∈ Set.centralizer (Set.centralizer
      (↑(amplified (ι := Fin (k + 1)) A) : Set (𝓗(Fin (k + 1)) →L[ℂ] 𝓗(Fin (k + 1))))) := by
  apply mem_bicommutant_amplified A (dilation e) _ 0
  intro i j
  rcases dilation_entry e hsa i j with h | ⟨l, hl⟩
  · rw [Set.mem_singleton_iff.mp h]
    exact zero_mem (Subalgebra.centralizer ℂ _)
  · rw [← hl]
    exact he l

private theorem extracted_column_bound {k : ℕ} (C : 𝓗(Fin (k + 1)) →L[ℂ] 𝓗(Fin (k + 1)))
    (hC : ‖C‖ ≤ 1) : ∑ i : Fin k, star (entry C i.succ 0) * entry C i.succ 0 ≤ 1 := by
  apply (column_bound (fun i : Fin k ↦ entry C i.succ 0)).mp
  intro v
  change ‖tail (C (insert 0 v))‖ ≤ ‖v‖
  have hn := C.le_of_opNorm_le hC (insert 0 v)
  have ht : ‖tail (C (insert 0 v))‖ ≤ ‖C (insert 0 v)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_tail (C (insert 0 v))]
    linarith [sq_nonneg ‖C (insert 0 v) 0‖]
  have hnorm : ‖insert (0 : Fin (k + 1)) v‖ = ‖v‖ :=
    PiLp.norm_single (β := fun _ : Fin (k + 1) ↦ H) 2 0 v
  exact ht.trans (by simpa only [hnorm, one_mul] using hn)

/-- A column of self-adjoint operators with squared sum at most one admits contractive
columns from the closed algebra approximating it on finitely many vectors.
`module: kaplansky-density.column` -/
theorem exists_column_forall_norm_sub_lt
    (A : StarSubalgebra ℂ 𝓑) (hA : IsClosed (A : Set 𝓑))
    {k n : ℕ} (e : Fin k → 𝓑)
    (he : ∀ i, e i ∈ Set.centralizer (Set.centralizer (A : Set 𝓑)))
    (hsa : ∀ i, IsSelfAdjoint (e i)) (hsum : ∑ i, e i * e i ≤ 1)
    (ξ : Fin n → H) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Fin k → 𝓑, (∀ i, b i ∈ A) ∧ ∑ i, star (b i) * b i ≤ 1 ∧
      ∀ i j, ‖e i (ξ j) - b i (ξ j)‖ < ε := by
  let E : StarSubalgebra ℂ (𝓗(Fin (k + 1)) →L[ℂ] 𝓗(Fin (k + 1))) := amplified A
  let W : 𝓗(Fin (k + 1)) →L[ℂ] 𝓗(Fin (k + 1)) := dilation e
  have hWsa : IsSelfAdjoint W := by simp [W, dilation, isSelfAdjoint_iff, add_comm]
  have hEc : IsClosed (E : Set (𝓗(Fin (k + 1)) →L[ℂ] 𝓗(Fin (k + 1)))) :=
    isClosed_amplified A hA
  obtain ⟨C, hC, _, hCn, hCξ⟩ := exists_norm_le_one_forall_norm_sub_lt E hEc W
    (dilation_mem_bicommutant A e he hsa) hWsa (norm_dilation_le_one e hsa hsum)
    (fun j ↦ insert 0 (ξ j)) hε
  refine ⟨fun i ↦ entry C i.succ 0, fun i ↦ hC i.succ 0, extracted_column_bound C hCn, ?_⟩
  intro i j
  have h := (PiLp.norm_apply_le (W (insert 0 (ξ j)) - C (insert 0 (ξ j))) i.succ).trans_lt (hCξ j)
  change ‖dilation e (insert 0 (ξ j)) i.succ - entry C i.succ 0 (ξ j)‖ < ε at h
  simpa only [(dilation_coords e (insert 0 (ξ j))).2, insert_same] using h

end CftAnyons.StarSubalgebra
