/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Star.Unitary

/-! # Conjugation by products of commuting unitaries

The factors that commute with the conjugated element cancel. -/

@[expose] public section

namespace Unitary

/-- Conjugation by a product is conjugation by the factors, one after the other.
Auxiliary to `module: charge-gates.exists`. -/
theorem mul_conj {B : Type*} [Semigroup B] [StarMul B] (a b T : B) :
    a * b * T * star (a * b) = a * (b * T * star b) * star a := by
  simp only [star_mul, mul_assoc]

/-- Two products of commuting unitaries conjugate `A` to the same element if they differ only in
factors that commute with `A`. Auxiliary to `module: charge-gates.exists`. -/
theorem list_prod_conj_congr {B ι : Type*} [Monoid B] [StarMul B] {G G' : ι → B}
    (hU : ∀ i, G i ∈ unitary B) (hU' : ∀ i, G' i ∈ unitary B) {A : B} {l : List ι}
    (hl : l.Pairwise fun i j ↦ Commute (G i) (G j))
    (hl' : l.Pairwise fun i j ↦ Commute (G' i) (G' j))
    (h : ∀ i ∈ l, G i = G' i ∨ Commute (G i) A ∧ Commute (G' i) A) :
    (l.map G).prod * A * star (l.map G).prod = (l.map G').prod * A * star (l.map G').prod := by
  have cancel {F : ι → B} (hF : ∀ i, F i ∈ unitary B) {i : ι} {l : List ι}
      (hi : ∀ j ∈ l, Commute (F i) (F j)) (hA : Commute (F i) A) :
      F i * ((l.map F).prod * A * star (l.map F).prod) * star (F i) =
        (l.map F).prod * A * star (l.map F).prod := by
    have hP : Commute (F i) (l.map F).prod := Commute.list_prod_right _ _ fun b hb ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
      exact hi j hj
    have hPu : (l.map F).prod ∈ unitary B := Submonoid.list_prod_mem _ fun b hb ↦ by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      exact hF j
    have hP' : Commute (F i) (star (l.map F).prod) :=
      Commute.units_inv_right (u := toUnits ⟨_, hPu⟩) hP
    rw [((hP.mul_right hA).mul_right hP').eq, mul_assoc, mul_star_self_of_mem (hF i), mul_one]
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.pairwise_cons] at hl hl'
    have ih := ih hl.2 hl'.2 h.2
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_conj, mul_conj]
    rcases h.1 with h | h
    · rw [ih, h]
    · rw [cancel hU hl.1 h.1, cancel hU' hl'.1 h.2, ih]

end Unitary
