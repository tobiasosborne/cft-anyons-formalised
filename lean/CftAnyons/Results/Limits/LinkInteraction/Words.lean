/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LinkInteraction

/-!
# Words of moves

An interaction is a sum of moves `T p`, each of which adds a label `g p` to a register and acts by
`S p` on a small space. Between the moves stands an operator that is diagonal in the registers. The
product is a sum over all words of moves.
-/

@[expose] public section

namespace CftAnyons

/-- The expansion of a perturbation series in words of moves. The space of the register `ω` is
the range of `I ω`. The move `T p` leads from the register `ω` to `ω + g p`, and `R` multiplies the
register `ω` by `ρ ω`. -/
theorem comp_eq_sum_words {X E ι Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] [AddCommMonoid Ω] {I : Ω → X →L[ℂ] E}
    {T : ι → E →L[ℂ] E} {S : ι → X →L[ℂ] X} {g : ι → Ω} {R : E →L[ℂ] E} {ρ : Ω → ℂ}
    (hT : ∀ p ω, T p ∘L I ω = I (ω + g p) ∘L S p) (hR : ∀ ω, R ∘L I ω = ρ ω • I ω) (i : ℕ) :
    (R * ((∑ p, T p) * R) ^ i) ∘L I 0 = ∑ p : Fin i → ι,
      (∏ l : Fin (i + 1), ρ (∑ m : Fin i, if m.val < l.val then g (p m) else 0)) •
        (I (∑ m, g (p m)) ∘L (List.ofFn fun m ↦ S (p m)).reverse.prod) := by
  induction i with
  | zero =>
    rw [pow_zero, mul_one, hR]
    ext
    simp
  | succ i ih =>
    have h1 : R * ((∑ p, T p) * R) ^ (i + 1) =
        R * (∑ p, T p) * (R * ((∑ p, T p) * R) ^ i) := by
      rw [pow_succ']
      simp only [mul_assoc]
    rw [h1, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, ih,
      ← (Fin.snocEquiv fun _ : Fin (i + 1) ↦ ι).sum_comp, Fintype.sum_prod_type_right,
      ContinuousLinearMap.comp_finsetSum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h2 (ω : Ω) (A : X →L[ℂ] X) : (R ∘L ∑ q, T q) ∘L (I ω ∘L A) =
        ∑ q, ρ (ω + g q) • (I (ω + g q) ∘L (S q * A)) := by
      rw [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (T q), hT,
        ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc R, hR,
        ContinuousLinearMap.smul_comp]
      rfl
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.mul_def, h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_smul, Fin.prod_univ_castSucc (n := i + 1), List.ofFn_succ']
    simp only [Fin.snocEquiv_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.val_castSucc, Fin.val_last, List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.prod_append, List.prod_singleton, Nat.lt_succ_self, ite_true]
    congr 2
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [ite_eq_right (by lia), add_zero]
    · congr 2
      exact Finset.sum_congr rfl fun m _ ↦ (ite_eq_left (by lia)).symm

/-- If every proper nonempty set of vertices has an edge to its complement, then a function on the
vertices with equal values at the ends of every edge is constant. -/
theorem eq_of_cutSize_pos {V E A : Type*} [Fintype V] [Fintype E] {s t : E → V} [DecidableEq V]
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 0 < cutSize s t S) {θ : V → A}
    (hθ : ∀ e, θ (s e) = θ (t e)) (x y : V) : θ x = θ y := by
  classical
  by_contra hxy
  refine (hcut (Finset.univ.filter fun v ↦ θ v = θ y) ⟨y, by simp⟩ fun h ↦ hxy ?_).ne' ?_
  · simpa using (Finset.ext_iff.1 h x).2 (Finset.mem_univ x)
  · simp [cutSize, hθ]

/-- If every vertex moves the same nonzero label once, in the order `π`, then after `l` moves the
occupied registers are those of the edges between the first `l` vertices and the others. -/
theorem card_filter_sum_ne_zero {V E A : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [AddCommGroup A] [DecidableEq A] {n : ℕ} (s t : E → V) (π : Fin n ≃ V) {q : A} (hq : q ≠ 0)
    (l : ℕ) : (Finset.univ.filter fun e ↦ (∑ m : Fin n, if m.val < l then
      (if s e = π m then q else 0) - (if t e = π m then q else 0) else 0) ≠ 0).card =
      cutSize s t (Finset.univ.filter fun v ↦ (π.symm v).val < l) := by
  have h (x : V) : (∑ m : Fin n, if m.val < l then (if x = π m then q else 0) else 0) =
      if (π.symm x).val < l then q else 0 := by
    rw [Finset.sum_eq_single (π.symm x)]
    · simp
    · intro m _ hm
      rw [ite_eq_right fun h : x = π m ↦ hm (by simp [h]), ite_self]
    · simp
  rw [cutSize]
  congr 1
  refine Finset.filter_congr fun e _ ↦ ?_
  have h2 : (∑ m : Fin n, if m.val < l then
      (if s e = π m then q else 0) - (if t e = π m then q else 0) else 0) =
      (if (π.symm (s e)).val < l then q else 0) - if (π.symm (t e)).val < l then q else 0 := by
    rw [← h, ← h, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
  rw [h2]
  simp only [Finset.mem_filter_univ]
  split_ifs with h3 h4 h4 <;> simp [h3, h4, hq]

/-- A sum over the words in which every vertex occurs once, whose terms vanish unless all labels
agree, is a sum over the orders of the vertices and one label. -/
theorem sum_bijective_words {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [AddCommMonoid M] {n : ℕ} [NeZero n] (F : (Fin n → V × A) → M)
    (hF : ∀ p, (Function.Bijective fun m ↦ (p m).1) → (∃ m m', (p m).2 ≠ (p m').2) → F p = 0) :
    ∑ p, (open scoped Classical in if Function.Bijective fun m ↦ (p m).1 then F p else 0) =
      ∑ π : Fin n ≃ V, ∑ q, F fun m ↦ (π m, q) := by
  classical
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (fun (x : (Fin n ≃ V) × A) m ↦ (x.1 m, x.2)) ?_ _ _ ?_ ?_).symm
  · intro x y hxy
    refine Prod.ext (Equiv.ext fun m ↦ (Prod.ext_iff.1 (congrFun hxy m)).1) ?_
    exact (Prod.ext_iff.1 (congrFun hxy 0)).2
  · intro p hp
    split_ifs with h
    · refine hF p h ?_
      by_contra! h1
      exact hp ⟨(.ofBijective _ h, (p 0).2), funext fun m ↦ Prod.ext rfl (h1 0 m)⟩
    · rfl
  · intro x
    rw [ite_eq_left x.1.bijective]

end CftAnyons
