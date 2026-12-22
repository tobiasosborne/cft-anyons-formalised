/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! # Rearranging products over lists of partially commuting factors -/

@[expose] public section

namespace List

variable {M ι κ : Type*} [Monoid M]

/-- Two products over the same list are multiplied entry by entry if the later factors of the first
commute with the earlier ones of the second. -/
theorem prod_map_mul_of_pairwise {f f' : ι → M} :
    ∀ {l : List ι}, l.Pairwise (fun i j ↦ Commute (f j) (f' i)) →
      (l.map f).prod * (l.map f').prod = (l.map fun i ↦ f i * f' i).prod
  | [], _ => by simp
  | i :: l, h => by
    rw [pairwise_cons] at h
    have hc : Commute (l.map f).prod (f' i) := Commute.list_prod_left _ _ fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hy
      exact h.1 j hj
    simp only [map_cons, prod_cons, ← prod_map_mul_of_pairwise h.2]
    rw [mul_assoc, ← mul_assoc _ (f' i), hc.eq]
    simp only [mul_assoc]

/-- A product over two lists may be taken in the other order if factors of different entries of the
second list commute. -/
theorem prod_map_prod_map_comm (f : κ → ι → M) {l : List ι}
    (h : l.Pairwise fun i j ↦ ∀ a a', Commute (f a j) (f a' i)) : ∀ as : List κ,
      (as.map fun a ↦ (l.map (f a)).prod).prod = (l.map fun i ↦ (as.map fun a ↦ f a i).prod).prod
  | [] => by simp
  | a :: as => by
    simp only [map_cons, prod_cons]
    rw [prod_map_prod_map_comm f h as]
    refine prod_map_mul_of_pairwise (h.imp fun {i j} hij ↦ ?_)
    refine Commute.list_prod_right _ _ fun y hy ↦ ?_
    obtain ⟨a', -, rfl⟩ := mem_map.1 hy
    exact hij a a'

end List
