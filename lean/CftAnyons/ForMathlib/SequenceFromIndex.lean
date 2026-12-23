/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Data.Set.Basic
import Mathlib.Order.Basic

/-! # Sequences that follow given maps from some index on -/

@[expose] public section

/-- A property of the sequences that follow the maps `α` from the index `k` on holds for a family
that is given only from `k` on. -/
theorem Nat.forall_mem_of_forall_seq {A : ℕ → Type*} [∀ l, Nonempty (A l)]
    {α : ∀ l, A l → A (l + 1)} {S T : ∀ l, Set (A l)} {k : ℕ}
    (h : ∀ x : ∀ l, A l, x k ∈ S k → (∀ l ≥ k, x (l + 1) = α l (x l)) → ∀ l ≥ k, x l ∈ T l)
    (f : ∀ l, k ≤ l → A l) (h0 : f k le_rfl ∈ S k)
    (hf : ∀ l (hl : k ≤ l), f (l + 1) (hl.trans l.le_succ) = α l (f l hl)) (l : ℕ) (hl : k ≤ l) :
    f l hl ∈ T l := by
  classical
  let x (l : ℕ) : A l := if h : k ≤ l then f l h else Classical.arbitrary _
  have hx (l) (h : k ≤ l) : x l = f l h := dite_eq_left h
  have := h x (by rwa [hx k le_rfl]) (fun l hl ↦ by
    rw [hx l hl, hx (l + 1) (hl.trans l.le_succ), hf l hl]) l hl
  rwa [hx l hl] at this
