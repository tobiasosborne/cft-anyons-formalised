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

end CftAnyons
