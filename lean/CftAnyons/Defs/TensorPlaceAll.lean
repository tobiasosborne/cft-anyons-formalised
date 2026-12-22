/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorPairPlace
public import CftAnyons.Defs.TensorSlots
import CftAnyons.ForMathlib.IsometryCompression
import CftAnyons.ForMathlib.StrongConvergenceSpan
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # One operator per slot of a Hilbert tensor power

The operator `a 0 ⊗ … ⊗ a (n - 1)` acts by `a i` in slot `i`. The tensor power of an operator is the
case of a constant family. -/

@[expose] public section

noncomputable section

namespace CftAnyons.HilbertTensorPow

open scoped HilbertTensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {n : ℕ}

/-- The tensor product `a 0 ⊗ … ⊗ a (n - 1)` of one bounded operator per slot.
`db: tensor-place-all` -/
def placeAll (a : Fin n → E →L[ℂ] E) : HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n :=
  ((List.finRange n).map fun i ↦ place i (a i)).prod

/-- The value on product vectors. `db: tensor-place-all` -/
@[simp] theorem placeAll_ptmul (a : Fin n → E →L[ℂ] E) (v : Fin n → E) :
    placeAll a (ptmul v) = ptmul fun i ↦ a i (v i) := by
  rw [placeAll, prod_place_ptmul _ _ (List.nodup_finRange n)]
  simp

/-- For a constant family it is the tensor power of the operator. `db: tensor-place-all` -/
theorem placeAll_const (a : E →L[ℂ] E) : placeAll (fun _ : Fin n ↦ a) = map n a := rfl

/-- The product over the slots is multiplicative. `db: tensor-place-all` -/
theorem placeAll_mul (a b : Fin n → E →L[ℂ] E) :
    placeAll (fun i ↦ a i * b i) = placeAll a * placeAll b :=
  ext_ptmul fun v ↦ by simp [mul_apply_eq_comp]

/-- The adjoint is taken slot by slot. `db: tensor-place-all` -/
@[simp] theorem star_placeAll (a : Fin n → E →L[ℂ] E) :
    star (placeAll a) = placeAll fun i ↦ star (a i) :=
  ext_ptmul fun v ↦ ext_inner_ptmul fun w ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      placeAll_ptmul, placeAll_ptmul, inner_ptmul, inner_ptmul]
    exact Finset.prod_congr rfl fun i _ ↦ (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- It is unitary if every factor is. `db: tensor-place-all` -/
theorem placeAll_mem_unitary {a : Fin n → E →L[ℂ] E} (ha : ∀ i, a i ∈ unitary (E →L[ℂ] E)) :
    placeAll a ∈ unitary (HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n) :=
  Submonoid.list_prod_mem _ fun b hb ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    exact Unitary.map_mem (place i) (ha i)

/-- For strongly continuous families of unitaries it is strongly continuous.
`db: tensor-place-all` -/
theorem continuous_placeAll {X : Type*} [TopologicalSpace X]
    {u : X → Fin n → unitary (E →L[ℂ] E)}
    (hu : ∀ i ξ, Continuous fun s ↦ (u s i : E →L[ℂ] E) ξ) (z : HilbertTensorPow E n) :
    Continuous fun s ↦ placeAll (fun i ↦ (u s i : E →L[ℂ] E)) z := by
  have h (s : X) := ContinuousLinearMap.norm_le_one_of_mem_unitary
    (placeAll_mem_unitary fun i ↦ (u s i).2)
  refine continuous_iff_continuousAt.2 fun s₀ ↦
    ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span dense_span_ptmul
      zero_le_two (Filter.Eventually.of_forall fun s ↦ ?_) ?_ z
  · linarith [norm_sub_le (placeAll fun i ↦ (u s i : E →L[ℂ] E))
      (placeAll fun i ↦ (u s₀ i : E →L[ℂ] E)), h s, h s₀]
  · rintro _ ⟨v, rfl⟩
    simp only [placeAll_ptmul]
    exact (continuous_ptmul.comp (continuous_pi fun i ↦ hu i (v i))).tendsto s₀

/-- What commutes with every placed factor commutes with the product. `db: tensor-place-all` -/
theorem commute_placeAll {S : HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n}
    {a : Fin n → E →L[ℂ] E} (h : ∀ i, Commute S (place i (a i))) : Commute S (placeAll a) :=
  Commute.list_prod_right _ _ fun b hb ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    exact h i

/-- A product of unitaries conjugates an operator in slot `i` by its factor `u i`.
`db: tensor-place-all` -/
theorem placeAll_mul_place_mul_star {u : Fin n → E →L[ℂ] E} (hu : ∀ i, u i ∈ unitary (E →L[ℂ] E))
    (i : Fin n) (a : E →L[ℂ] E) :
    placeAll u * place i a * star (placeAll u) = place i (u i * a * star (u i)) := by
  have h (j : Fin n) (x : E) : u j (star (u j) x) = x :=
    congrArg (fun T : E →L[ℂ] E ↦ T x) (Unitary.mul_star_self_of_mem (hu j))
  rw [star_placeAll]
  refine ext_ptmul fun v ↦ ?_
  simp only [mul_apply_eq_comp, place_ptmul, placeAll_ptmul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, h]

/-- Conjugation by a unitary in every slot acts on a two-slot operator through its two slots.
`db: tensor-place-all` -/
theorem placeAll_mul_placePair_mul_star {w : Fin n → E →L[ℂ] E}
    (hw : ∀ l, w l ∈ unitary (E →L[ℂ] E)) {i j : Fin n} (h : i ≠ j) (T : E ⊗̂ E →L[ℂ] E ⊗̂ E) :
    placeAll w * placePair i j h T * star (placeAll w) =
      placePair i j h
        (HilbertTensor.map (w i) (w j) * T * star (HilbertTensor.map (w i) (w j))) := by
  let P : unitary (HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n) :=
    ⟨placeAll w, placeAll_mem_unitary hw⟩
  let Q : unitary (E ⊗̂ E →L[ℂ] E ⊗̂ E) :=
    ⟨HilbertTensor.map (w i) (w j), HilbertTensor.map_mem_unitary (hw i) (hw j)⟩
  have hP : star P.val * P.val = 1 := Unitary.star_mul_self_of_mem P.2
  have hQ : star Q.val * Q.val = 1 := Unitary.star_mul_self_of_mem Q.2
  let φ : (E ⊗̂ E →L[ℂ] E ⊗̂ E) →⋆ₐ[ℂ] (HilbertTensorPow E n →L[ℂ] HilbertTensorPow E n) :=
    ((Unitary.conjStarAlgAut ℂ _ (star P)).toStarAlgHom.comp (placePair i j h)).comp
      (Unitary.conjStarAlgAut ℂ _ Q).toStarAlgHom
  have hφ (S : E ⊗̂ E →L[ℂ] E ⊗̂ E) :
      φ S = star P.val * placePair i j h (Q.val * S * star Q.val) * P.val := by
    change (star P).val * placePair i j h (Q.val * S * star Q.val) * star (star P).val = _
    simp
  have key : φ = placePair i j h := eq_placePair i j h fun a b ↦ by
    have hm : Q.val * HilbertTensor.map a b * star Q.val =
        HilbertTensor.map (w i * a * star (w i)) (w j * b * star (w j)) := by
      change HilbertTensor.map (w i) (w j) * _ * star (HilbertTensor.map (w i) (w j)) = _
      rw [HilbertTensor.star_map]
      exact HilbertTensor.ext_tmul fun x y ↦ by simp [mul_apply_eq_comp]
    rw [hφ, hm, placePair_map, ← placeAll_mul_place_mul_star hw, ← placeAll_mul_place_mul_star hw]
    change star P.val * ((P.val * _ * star P.val) * (P.val * _ * star P.val)) * P.val = _
    simp only [mul_assoc, hP, mul_one]
    rw [← mul_assoc (star P.val) P.val, hP, one_mul, ← mul_assoc (star P.val) P.val, hP, one_mul]
  have hT := hφ T
  rw [key] at hT
  have hP' : P.val * star P.val = 1 := Unitary.mul_star_self_of_mem P.2
  change P.val * _ * star P.val = placePair i j h (Q.val * T * star Q.val)
  rw [hT]
  simp only [mul_assoc, hP', mul_one]
  rw [← mul_assoc, hP', one_mul]

/-- A gate that carries the frame `w` in its two slots to the frame `w'` carries the product of `w`
over all slots to that of `w'`, if the two frames agree in the other slots.
`db: tensor-place-all` -/
theorem placePair_mul_placeAll {w w' : Fin n → E →L[ℂ] E}
    (hw : ∀ l, w l ∈ unitary (E →L[ℂ] E)) {i j : Fin n} (h : i ≠ j)
    (hww : ∀ l, l ≠ i → l ≠ j → w' l = w l) {T T' : E ⊗̂ E →L[ℂ] E ⊗̂ E}
    (hT : T * HilbertTensor.map (w i) (w j) = HilbertTensor.map (w' i) (w' j) * T') :
    placePair i j h T * placeAll w = placeAll w' * placePair i j h T' := by
  have hu (l) : star (w l) * w l = 1 := Unitary.star_mul_self_of_mem (hw l)
  have hP : star (placeAll w) * placeAll w = 1 :=
    Unitary.star_mul_self_of_mem (placeAll_mem_unitary hw)
  have hQ : HilbertTensor.map (w i) (w j) * star (HilbertTensor.map (w i) (w j)) = 1 :=
    Unitary.mul_star_self_of_mem (HilbertTensor.map_mem_unitary (hw i) (hw j))
  -- The change of frames happens in the two slots.
  have hd : placeAll w' = placePair i j h (HilbertTensor.map (w' i) (w' j) *
      star (HilbertTensor.map (w i) (w j))) * placeAll w := by
    have e : HilbertTensor.map (w' i) (w' j) * star (HilbertTensor.map (w i) (w j)) =
        HilbertTensor.map (w' i * star (w i)) (w' j * star (w j)) := by
      rw [HilbertTensor.star_map]
      exact HilbertTensor.ext_tmul fun x y ↦ by simp [mul_apply_eq_comp]
    have hs (l) (x : E) : star (w l) (w l x) = x :=
      congrArg (fun S : E →L[ℂ] E ↦ S x) (hu l)
    rw [e, placePair_map]
    refine ext_ptmul fun v ↦ ?_
    simp only [mul_apply_eq_comp, place_ptmul, placeAll_ptmul]
    congr 1
    funext l
    by_cases hi : l = i
    · subst hi; simp [h, hs]
    · by_cases hj : l = j
      · subst hj; simp [hi, hs]
      · simp [hi, hj, hww l hi hj]
  have hc : placeAll w * placePair i j h T' = placePair i j h (HilbertTensor.map (w i) (w j) * T' *
      star (HilbertTensor.map (w i) (w j))) * placeAll w := by
    rw [← placeAll_mul_placePair_mul_star hw, mul_assoc, hP, mul_one]
  have hs : star (HilbertTensor.map (w i) (w j)) * HilbertTensor.map (w i) (w j) = 1 :=
    Unitary.star_mul_self_of_mem (HilbertTensor.map_mem_unitary (hw i) (hw j))
  rw [hd, mul_assoc, hc, ← mul_assoc, ← map_mul]
  congr 2
  rw [mul_assoc, ← mul_assoc (star _), ← mul_assoc (star _), hs, one_mul, ← mul_assoc, ← hT,
    mul_assoc, hQ, mul_one]

/-- Example: two slots. -/
example (a b : E →L[ℂ] E) (x y : E) :
    placeAll ![a, b] (ptmul ![x, y]) = ptmul ![a x, b y] := by
  rw [placeAll_ptmul]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Example: with no slot it is the identity. -/
example (a : Fin 0 → E →L[ℂ] E) : placeAll a = 1 := rfl

end CftAnyons.HilbertTensorPow
