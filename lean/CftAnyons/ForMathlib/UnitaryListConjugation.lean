/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Algebra.Star.Unitary

/-! # Conjugation of a star subalgebra by a product of unitaries -/

@[expose] public section

variable {R B : Type*} [CommSemiring R] [StarRing R] [Semiring B] [StarRing B] [Algebra R B]
  [StarModule R B]

/-- An element that commutes with a unitary commutes with its adjoint. -/
theorem Commute.star_right_of_mem_unitary {U X : B} (h : Commute X U) (hU : U ∈ unitary B) :
    Commute X (star U) :=
  Commute.units_inv_right (u := Unitary.toUnits ⟨U, hU⟩) h

/-- If a unitary `U` intertwines `X` with `Y`, conjugation by `U` takes `X` to `Y`.
Auxiliary to `module: cut-change.change_all`. -/
theorem Unitary.conj_eq_of_mul_eq {B : Type*} [Monoid B] [StarMul B] {U : B} (hU : U ∈ unitary B)
    {X Y : B} (h : U * X = Y * U) : U * X * star U = Y := by
  rw [h, mul_assoc, Unitary.mul_star_self_of_mem hU, mul_one]

/-- A product of unitaries, each of which lies in `S` or commutes with `S`, preserves `S`. -/
theorem StarSubalgebra.list_prod_conj_mem (S : StarSubalgebra R B) {l : List B}
    (hU : ∀ U ∈ l, U ∈ unitary B) (h : ∀ U ∈ l, U ∈ S ∨ ∀ X ∈ S, Commute U X) {A : B}
    (hA : A ∈ S) : l.prod * A * star l.prod ∈ S := by
  induction l with
  | nil => simpa using hA
  | cons U l ih =>
    simp only [List.forall_mem_cons] at hU h
    have hX := ih hU.2 h.2
    have he : (U :: l).prod * A * star (U :: l).prod =
        U * (l.prod * A * star l.prod) * star U := by
      simp only [List.prod_cons, star_mul, mul_assoc]
    rw [he]
    rcases h.1 with hS | hS
    · exact mul_mem (mul_mem hS hX) (star_mem hS)
    · rwa [(commute_unitary_iff_star_right_conjugate hU.1).mp (hS _ hX)]

/-- A product of commuting unitaries, each of which lies in `S` or commutes with `A ∈ S`,
conjugates `A` into `S`. -/
theorem StarSubalgebra.list_prod_conj_mem_of_pairwise (S : StarSubalgebra R B) {l : List B}
    (hU : ∀ U ∈ l, U ∈ unitary B) (hl : l.Pairwise Commute) {A : B}
    (h : ∀ U ∈ l, U ∈ S ∨ Commute U A) (hA : A ∈ S) : l.prod * A * star l.prod ∈ S := by
  induction l with
  | nil => simpa using hA
  | cons U l ih =>
    simp only [List.forall_mem_cons] at hU h
    rw [List.pairwise_cons] at hl
    have hX := ih hU.2 hl.2 h.2
    have he : (U :: l).prod * A * star (U :: l).prod =
        U * (l.prod * A * star l.prod) * star U := by
      simp only [List.prod_cons, star_mul, mul_assoc]
    rw [he]
    rcases h.1 with hS | hS
    · exact mul_mem (mul_mem hS hX) (star_mem hS)
    · have hP : Commute U l.prod := Commute.list_prod_right _ _ hl.1
      have hPu : l.prod ∈ unitary B := Submonoid.list_prod_mem _ hU.2
      rwa [(commute_unitary_iff_star_right_conjugate hU.1).mp
        ((hP.mul_right hS).mul_right (hP.star_right_of_mem_unitary hPu))]
