/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorSlots
import CftAnyons.ForMathlib.StrongConvergenceSpan
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # One operator per slot of a Hilbert tensor power

The operator `a 0 ⊗ … ⊗ a (n - 1)` acts by `a i` in slot `i`. The tensor power of an operator is the
case of a constant family. -/

@[expose] public section

noncomputable section

namespace CftAnyons.HilbertTensorPow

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

private theorem norm_le_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {a : K →L[ℂ] K} (ha : a ∈ unitary (K →L[ℂ] K)) : ‖a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul]; exact ((Unitary.linearIsometryEquiv ⟨a, ha⟩).norm_map ξ).le

/-- For strongly continuous families of unitaries it is strongly continuous.
`db: tensor-place-all` -/
theorem continuous_placeAll {X : Type*} [TopologicalSpace X]
    {u : X → Fin n → unitary (E →L[ℂ] E)}
    (hu : ∀ i ξ, Continuous fun s ↦ (u s i : E →L[ℂ] E) ξ) (z : HilbertTensorPow E n) :
    Continuous fun s ↦ placeAll (fun i ↦ (u s i : E →L[ℂ] E)) z := by
  have h (s : X) := norm_le_one (placeAll_mem_unitary fun i ↦ (u s i).2)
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
