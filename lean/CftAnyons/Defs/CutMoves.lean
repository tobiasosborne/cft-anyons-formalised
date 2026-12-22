/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.InterleavedLabels
public import CftAnyons.Defs.TensorPairPlace
public import CftAnyons.Defs.TensorSlots
public import CftAnyons.Defs.TransitionGate
import CftAnyons.Defs.TensorPlaceAll
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # The gates of all cuts

A cut `i` of a circle with `n` cuts separates the slots `i - 1` and `i` of a tensor power. Moving
all cuts applies one gate per cut, first at the even and then at the odd labels. Inserting one cut
in every cell applies one gate per cell, in the slots `2 i` and `2 i + 1`. Both products are
covariant if the unitaries to two copies are. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-! ### Covariance of one gate -/

/-- The tensor power of a unitary carries the placement of `T'` to that of `T` if its tensor square
carries `T'` to `T`. -/
private theorem placePair_mul_map_of_unitary (u : unitary (H →L[ℂ] H)) {i j : Fin n} (h : i ≠ j)
    {T T' : H ⊗̂ H →L[ℂ] H ⊗̂ H}
    (hT : T * HilbertTensor.map (u : H →L[ℂ] H) u = HilbertTensor.map (u : H →L[ℂ] H) u * T') :
    placePair i j h T * map n (u : H →L[ℂ] H) = map n (u : H →L[ℂ] H) * placePair i j h T' := by
  let P : unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
    ⟨map n (u : H →L[ℂ] H), map_mem_unitary u.2⟩
  let Q : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
    ⟨HilbertTensor.map (u : H →L[ℂ] H) u, HilbertTensor.map_mem_unitary u.2 u.2⟩
  have hP : star P.val * P.val = 1 := Unitary.star_mul_self_of_mem P.2
  have hP' : P.val * star P.val = 1 := Unitary.mul_star_self_of_mem P.2
  have hu : star u.val * u.val = 1 := Unitary.star_mul_self_of_mem u.2
  let φ : (H ⊗̂ H →L[ℂ] H ⊗̂ H) →⋆ₐ[ℂ] (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
    ((Unitary.conjStarAlgAut ℂ _ P).toStarAlgHom.comp (placePair i j h)).comp
      (Unitary.conjStarAlgAut ℂ _ (star Q)).toStarAlgHom
  have hφ (S : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
      φ S = P.val * placePair i j h (star Q.val * S * Q.val) * star P.val := by
    change P.val * placePair i j h ((star Q).val * S * star (star Q).val) * star P.val = _
    simp
  have hpl (k : Fin n) (a : H →L[ℂ] H) :
      P.val * place k (star u.val * a * u.val) * star P.val = place k a := by
    have := placeAll_mul_place_mul_star (fun _ : Fin n ↦ u.2) k (star u.val * a * u.val)
    rw [placeAll_const] at this
    refine this.trans (congrArg _ ?_)
    have hu' : u.val * star u.val = 1 := Unitary.mul_star_self_of_mem u.2
    rw [← mul_assoc, ← mul_assoc, hu', one_mul, mul_assoc, hu', mul_one]
  have key : φ = placePair i j h := eq_placePair i j h fun a b ↦ by
    have hm : star Q.val * HilbertTensor.map a b * Q.val =
        HilbertTensor.map (star u.val * a * u.val) (star u.val * b * u.val) := by
      change star (HilbertTensor.map u.val u.val) * _ * HilbertTensor.map u.val u.val = _
      rw [HilbertTensor.star_map]
      exact HilbertTensor.ext_tmul fun x y ↦ by simp [mul_apply_eq_comp]
    rw [hφ, hm, placePair_map, ← hpl i a, ← hpl j b]
    simp only [mul_assoc]
    rw [← mul_assoc (star P.val) P.val, hP, one_mul]
  have hT' : star Q.val * T * Q.val = T' := by
    rw [mul_assoc, show T * Q.val = Q.val * T' from hT, ← mul_assoc,
      Unitary.star_mul_self_of_mem Q.2, one_mul]
  have := hφ T
  rw [key, hT'] at this
  change placePair i j h T * P.val = P.val * _
  rw [this, mul_assoc, hP, mul_one]

/-- The gate between covariant unitaries, placed in two slots, is covariant. -/
private theorem placeGate_mul_map (u : unitary (H →L[ℂ] H)) {i j : Fin n} (hij : i ≠ j)
    {V V' W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (h : ∀ η, V ((u : H →L[ℂ] H) η) = HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (W η))
    (h' : ∀ η, V' ((u : H →L[ℂ] H) η) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (W' η)) :
    placePair i j hij (transitionGate V V').val * map n (u : H →L[ℂ] H) =
      map n (u : H →L[ℂ] H) * placePair i j hij (transitionGate W W').val := by
  refine placePair_mul_map_of_unitary u hij ?_
  ext z
  obtain ⟨η, rfl⟩ := W.surjective z
  change V' (V.symm (HilbertTensor.map _ _ (W η))) = HilbertTensor.map _ _ (W' (W.symm (W η)))
  rw [← h, V.symm_apply_apply, h', W.symm_apply_apply]

private theorem prod_mul_eq_mul_prod {M ι : Type*} [Monoid M] {P : M} {G G' : ι → M}
    (h : ∀ i, G i * P = P * G' i) (l : List ι) : (l.map G).prod * P = P * (l.map G').prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc, h,
      mul_assoc]

/-! ### Moving all cuts -/

section moves

variable [NeZero n]

/-- The gates from `V i` to `V' i` in the slots `i - 1` and `i` for all cuts `i`, first those of the
even labels, then those of the odd ones. Neighbouring gates need not commute. For `n = 1` it is the
identity. `db: cut-moves` -/
noncomputable def moveGates (V V' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
  (((List.finRange n).filter (fun i ↦ i.val % 2 = 1) ++
    (List.finRange n).filter (fun i ↦ i.val % 2 = 0)).map fun i ↦
      if h : i - 1 ≠ i then
        Unitary.map (StarMonoidHom.ofClass (placePair (i - 1) i h)) (transitionGate (V i) (V' i))
      else 1).prod

/-- With at least two cuts the operator is the product of the gates of the odd labels and those of
the even labels. `db: cut-moves` -/
theorem moveGates_val (V V' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) (hi : ∀ i : Fin n, i - 1 ≠ i) :
    (moveGates V V').val = (((List.finRange n).filter fun i ↦ i.val % 2 = 1).map fun i ↦
          placePair (i - 1) i (hi i) (transitionGate (V i) (V' i)).val).prod *
        (((List.finRange n).filter fun i ↦ i.val % 2 = 0).map fun i ↦
          placePair (i - 1) i (hi i) (transitionGate (V i) (V' i)).val).prod := by
  simp only [moveGates, dite_eq_left (hi _), List.map_append, List.prod_append, Submonoid.coe_mul,
    Submonoid.coe_list_prod, List.map_map]
  rfl

/-- Moving no cut is the identity. `db: cut-moves` -/
@[simp] theorem moveGates_self (V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) : moveGates V V = 1 :=
  List.prod_eq_one fun g hg ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    split_ifs
    · rw [transitionGate_self, map_one]
    · rfl

/-- If a unitary `u` carries `W, W'` to `V, V'`, its tensor power carries the moves from `W` to `W'`
to those from `V` to `V'`. `db: cut-moves` -/
theorem moveGates_mul_map (u : unitary (H →L[ℂ] H)) {V V' W W' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (h : ∀ i η, V i ((u : H →L[ℂ] H) η) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (W i η))
    (h' : ∀ i η, V' i ((u : H →L[ℂ] H) η) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (W' i η)) :
    (moveGates V V').val * map n (u : H →L[ℂ] H) =
      map n (u : H →L[ℂ] H) * (moveGates W W').val := by
  simp only [moveGates, Submonoid.coe_list_prod, List.map_map]
  refine prod_mul_eq_mul_prod (fun i ↦ ?_) _
  by_cases hi : i - 1 ≠ i
  · simp only [Function.comp_apply, dite_eq_left hi]
    exact placeGate_mul_map u hi (h i) (h' i)
  · simp only [Function.comp_apply, dite_eq_right hi, OneMemClass.coe_one, one_mul, mul_one]

/-- Example: a single cut has no pair of slots, so nothing is moved. -/
example (V V' : Fin 1 → H ≃ₗᵢ[ℂ] H ⊗̂ H) : moveGates V V' = 1 := by
  simp [moveGates]

/-- Example: for two cuts the gate at cut `0` acts first, in the slots `1, 0`, then the gate at cut
`1` in the slots `0, 1`. -/
example (V V' : Fin 2 → H ≃ₗᵢ[ℂ] H ⊗̂ H) : (moveGates V V').val =
    placePair 0 1 (by decide) (transitionGate (V 1) (V' 1)).val *
      placePair 1 0 (by decide) (transitionGate (V 0) (V' 0)).val := by
  rw [moveGates_val V V' (by decide)]
  simp [List.finRange_succ]
  rfl

end moves

/-! ### Inserting a cut in every cell -/

/-- The gates from `S i` to `V i` in the slots `2 i` and `2 i + 1` for all cells `i`. The pairs of
slots are disjoint. `db: cut-inserts` -/
noncomputable def insertGates (S V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)) :=
  ((List.finRange n).map fun i ↦
    Unitary.map (StarMonoidHom.ofClass (placePair (evenLabel i) (oddLabel i)
      (evenLabel_ne_oddLabel i i))) (transitionGate (S i) (V i))).prod

/-- The operator is the product of the placed gates. `db: cut-inserts` -/
theorem insertGates_val (S V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    (insertGates S V).val = ((List.finRange n).map fun i ↦ placePair (evenLabel i) (oddLabel i)
      (evenLabel_ne_oddLabel i i) (transitionGate (S i) (V i)).val).prod := by
  rw [insertGates, Submonoid.coe_list_prod, List.map_map]
  rfl

/-- The gates from a family to itself are the identity. `db: cut-inserts` -/
@[simp] theorem insertGates_self (V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) : insertGates V V = 1 :=
  List.prod_eq_one fun g hg ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    rw [transitionGate_self, map_one]

/-- If a unitary `u` carries `T, W` to `S, V`, its tensor power carries the gates from `T` to `W` to
those from `S` to `V`. `db: cut-inserts` -/
theorem insertGates_mul_map (u : unitary (H →L[ℂ] H)) {S V T W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (h : ∀ i η, S i ((u : H →L[ℂ] H) η) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (T i η))
    (h' : ∀ i η, V i ((u : H →L[ℂ] H) η) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (W i η)) :
    (insertGates S V).val * map (2 * n) (u : H →L[ℂ] H) =
      map (2 * n) (u : H →L[ℂ] H) * (insertGates T W).val := by
  rw [insertGates_val, insertGates_val]
  exact prod_mul_eq_mul_prod (fun i ↦ placeGate_mul_map u _ (h i) (h' i)) _

/-- Example: for one cell it is the gate in the slots `0, 1`. -/
example (S V : Fin 1 → H ≃ₗᵢ[ℂ] H ⊗̂ H) : (insertGates S V).val =
    placePair (0 : Fin 2) 1 (by decide) (transitionGate (S 0) (V 0)).val := by
  rw [insertGates_val]
  simp [List.finRange_succ]
  rfl

end CftAnyons
