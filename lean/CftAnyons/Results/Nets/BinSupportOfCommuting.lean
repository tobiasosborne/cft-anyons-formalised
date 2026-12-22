/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords

/-!
# Operators that commute with the matrix units of the other bins

On a space with a Hilbert basis of words, let `O` commute with the matrix units of every bin outside
`A`. Then `O` is supported on `A`. This is the converse of `IsBinSupportedOn.commute` for finitely
many bins.

The matrix unit of bin `i` for the letters `x` and `y` changes the letter `y` at `i` to `x` and
kills the words with another letter at `i`. Commutation makes the matrix element of `O` between two words
vanish if their letters at `i` differ, and otherwise independent of the common letter. The letters
outside `A` are then changed one after the other to those of a fixed word.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace
open ContinuousLinearMap Function

namespace CftAnyons

section

variable {ι β E : Type*} [DecidableEq ι] [DecidableEq β] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {b : HilbertBasis (ι → β) ℂ E} {O T : E →L[ℂ] E}
  {i : ι} {x y : β}

/-- The adjoint of the matrix unit for `x` and `y` is the matrix unit for `y` and `x`. -/
private theorem adjoint_matrixUnit (hT : ∀ w, T (b w) = if w i = y then b (update w i x) else 0)
    (w : ι → β) : (T†) (b w) = if w i = x then b (update w i y) else 0 := by
  classical
  refine b.repr.injective (lp.ext (funext fun v ↦ ?_))
  have h : (v i = y ∧ update v i x = w) ↔ (w i = x ∧ v = update w i y) := by
    constructor
    · rintro ⟨rfl, rfl⟩
      simp
    · rintro ⟨rfl, rfl⟩
      simp
  have ho := orthonormal_iff_ite.1 b.orthonormal
  rw [b.repr_apply_apply, b.repr_apply_apply, adjoint_inner_right, hT]
  calc ⟪if v i = y then b (update v i x) else 0, b w⟫_ℂ
      = if v i = y ∧ update v i x = w then 1 else 0 := by
        by_cases hv : v i = y <;> simp [hv, ho]
    _ = if w i = x ∧ v = update w i y then 1 else 0 := by simp only [h]
    _ = ⟪b v, if w i = x then b (update w i y) else 0⟫_ℂ := by
        by_cases hw : w i = x <;> simp [hw, ho]

/-- An operator that commutes with the matrix units of a bin has no matrix element between words
with different letters there. -/
private theorem inner_eq_zero_of_commute {w w' : ι → β}
    (hT : ∀ v, T (b v) = if v i = w' i then b (update v i (w' i)) else 0) (hO : Commute O T)
    (hw : w i ≠ w' i) : ⟪b w, O (b w')⟫_ℂ = 0 := by
  have h : T (b w') = b w' := by simp [hT]
  rw [← h, ← mul_apply_eq_comp, hO.eq, mul_apply_eq_comp, ← adjoint_inner_left,
    adjoint_matrixUnit hT, ite_eq_right hw, inner_zero_left]

/-- An operator that commutes with the matrix units of a bin has matrix elements that do not depend
on a common letter there. -/
private theorem inner_update_of_commute {w w' : ι → β}
    (hT : ∀ v, T (b v) = if v i = w' i then b (update v i x) else 0) (hO : Commute O T)
    (hw : w i = w' i) : ⟪b (update w i x), O (b (update w' i x))⟫_ℂ = ⟪b w, O (b w')⟫_ℂ := by
  have h : T (b w') = b (update w' i x) := by simp [hT]
  rw [← h, ← mul_apply_eq_comp, hO.eq, mul_apply_eq_comp, ← adjoint_inner_left,
    adjoint_matrixUnit hT]
  simp [← hw]

end

/-- An operator that commutes with the matrix units of all bins outside `A` is supported on `A`.
`module: bin-support-of-commuting.main` -/
theorem isBinSupportedOn_of_commute {ι β E : Type*} [Finite ι] [DecidableEq ι] [DecidableEq β]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {b : HilbertBasis (ι → β) ℂ E} {A : Set ι} {O : E →L[ℂ] E}
    (h : ∀ i ∉ A, ∀ x y : β, ∃ T : E →L[ℂ] E,
      (∀ w, T (b w) = if w i = y then b (Function.update w i x) else 0) ∧ Commute O T) :
    IsBinSupportedOn b A O := by
  classical
  rcases isEmpty_or_nonempty (ι → β) with hι | ⟨⟨v⟩⟩
  · exact ⟨0, fun w ↦ hι.elim w⟩
  have key (w w' : ι → β) (F : Finset ι) : (∀ i ∈ F, i ∉ A) → (∀ i ∈ F, w i = w' i) →
      ⟪b (F.piecewise v w), O (b (F.piecewise v w'))⟫_ℂ = ⟪b w, O (b w')⟫_ℂ := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i G hi ih =>
      intro hA hw
      rw [Finset.forall_mem_insert] at hA hw
      obtain ⟨T, hT, hO⟩ := h i hA.1 (v i) (G.piecewise v w' i)
      rw [Finset.piecewise_insert, Finset.piecewise_insert, inner_update_of_commute hT hO,
        ih hA.2 hw.2]
      simpa [hi] using hw.1
  let ext (p : A → β) : ι → β := fun i ↦ if hi : i ∈ A then p ⟨i, hi⟩ else v i
  refine ⟨fun p q ↦ ⟪b (ext p), O (b (ext q))⟫_ℂ, fun w w' ↦ ?_⟩
  split_ifs with hw
  · change _ = ⟪b (ext fun i ↦ w i), O (b (ext fun i ↦ w' i))⟫_ℂ
    have hext (w : ι → β) : ext (fun i ↦ w i) = (Set.toFinite Aᶜ).toFinset.piecewise v w := by
      funext i
      by_cases hi : i ∈ A <;> simp [ext, Finset.piecewise, hi]
    rw [hext, hext, key w w' _ (by simp) (by simpa using hw)]
  · push Not at hw
    obtain ⟨i, hi, hne⟩ := hw
    obtain ⟨T, hT, hO⟩ := h i hi (w' i) (w' i)
    exact inner_eq_zero_of_commute hT hO hne

end CftAnyons
