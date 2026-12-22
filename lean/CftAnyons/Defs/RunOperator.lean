/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
public import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.HilbertBasisEmbedding

/-! # Operators on the words of a set of bins

For a Hilbert basis indexed by the words `ν → β` and a set `A` of bins, an operator on the
square-summable functions of the words on `A` acts as `o ⊗ 1`. -/

@[expose] public section

noncomputable section

open ContinuousLinearMap

namespace CftAnyons

open scoped HilbertTensor InnerProductSpace

variable {ν β 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
  (B : HilbertBasis (ν → β) ℂ 𝒟) (A : Set ν)

private theorem exists_split :
    ∃ U : 𝒟 ≃ₗᵢ[ℂ] lp (fun _ : A → β ↦ ℂ) 2 ⊗̂ lp (fun _ : {j // j ∉ A} → β ↦ ℂ) 2,
      ∀ w, U (B w) = HilbertTensor.tmul (ell2Basis _ fun j : A ↦ w j)
        (ell2Basis _ fun j : {j // j ∉ A} ↦ w j) := by
  classical
  let b := (ell2Basis (A → β)).tensor (ell2Basis ({j // j ∉ A} → β))
  let e : (ν → β) ≃ (A → β) × ({j // j ∉ A} → β) := Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ β
  have hr : Set.range (b ∘ e) = Set.range b := e.surjective.range_comp b
  let b' := HilbertBasis.mk (v := b ∘ e) (b.orthonormal.comp e e.injective)
    (by rw [hr]; exact b.dense_span.ge)
  refine ⟨B.repr.trans b'.repr.symm, fun w ↦ ?_⟩
  rw [LinearIsometryEquiv.trans_apply, B.repr_self, b'.repr_symm_single, HilbertBasis.coe_mk]
  exact HilbertBasis.tensor_apply _ _ _ _

/-- The operator `o ⊗ 1`: `o` on the words on `A`, the identity off `A`. `db: run-operator` -/
@[no_expose] def onRun (o : lp (fun _ : A → β ↦ ℂ) 2 →L[ℂ] lp (fun _ : A → β ↦ ℂ) 2) :
    𝒟 →L[ℂ] 𝒟 :=
  let U := (exists_split B A).choose
  U.symm.toLinearIsometry.toContinuousLinearMap ∘L HilbertTensor.map o 1 ∘L
    U.toLinearIsometry.toContinuousLinearMap

/-- The unitary that splits every word into its letters on `A` and off `A` carries the run operator
of `o` to `o ⊗ 1`, for all `o` at once. This determines the run operators. `db: run-operator` -/
theorem exists_unitary_onRun :
    ∃ U : 𝒟 ≃ₗᵢ[ℂ] lp (fun _ : A → β ↦ ℂ) 2 ⊗̂ lp (fun _ : {j // j ∉ A} → β ↦ ℂ) 2,
      (∀ w, U (B w) = HilbertTensor.tmul (ell2Basis _ fun j : A ↦ w j)
        (ell2Basis _ fun j : {j // j ∉ A} ↦ w j)) ∧
      ∀ (o : lp (fun _ : A → β ↦ ℂ) 2 →L[ℂ] lp (fun _ : A → β ↦ ℂ) 2) (x : 𝒟),
        U (onRun B A o x) = HilbertTensor.map o 1 (U x) :=
  ⟨(exists_split B A).choose, (exists_split B A).choose_spec, fun _ _ ↦
    (exists_split B A).choose.apply_symm_apply _⟩

open Classical in
/-- The matrix elements of a run operator. `db: run-operator` -/
theorem inner_onRun (o : lp (fun _ : A → β ↦ ℂ) 2 →L[ℂ] lp (fun _ : A → β ↦ ℂ) 2)
    (v w : ν → β) : ⟪B v, onRun B A o (B w)⟫_ℂ = if ∀ j ∉ A, v j = w j then
      ⟪ell2Basis _ fun j : A ↦ v j, o (ell2Basis _ fun j : A ↦ w j)⟫_ℂ else 0 := by
  obtain ⟨U, hU, h⟩ := exists_unitary_onRun B A
  rw [← U.inner_map_map, h, hU, hU, HilbertTensor.map_tmul, HilbertTensor.inner_tmul,
    one_apply_eq_self, inner_ell2Basis, mul_ite, mul_one, mul_zero]
  simp only [funext_iff, Subtype.forall]

/-- The run operator of the identity. `db: run-operator` -/
@[simp] theorem onRun_one : onRun B A 1 = 1 := by
  obtain ⟨U, -, h⟩ := exists_unitary_onRun B A
  exact ContinuousLinearMap.ext fun x ↦ U.injective (by rw [h, HilbertTensor.map_one]; rfl)

/-- Example: two bins with the letters 0 and 1. An operator on the first bin has a matrix element
between words that agree in the second bin, and none between words that differ there. -/
example (o : lp (fun _ : ({0} : Set (Fin 2)) → Fin 2 ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : ({0} : Set (Fin 2)) → Fin 2 ↦ ℂ) 2) :
    ⟪ell2Basis (Fin 2 → Fin 2) ![0, 1], onRun (ell2Basis _) {0} o (ell2Basis _ ![1, 1])⟫_ℂ =
        ⟪ell2Basis _ fun _ ↦ 0, o (ell2Basis _ fun _ ↦ 1)⟫_ℂ ∧
      ⟪ell2Basis (Fin 2 → Fin 2) ![0, 1], onRun (ell2Basis _) {0} o (ell2Basis _ ![1, 0])⟫_ℂ =
        0 := by
  have h (a c : Fin 2) : (fun j : ({0} : Set (Fin 2)) ↦ ![a, c] j) = fun _ ↦ a := by
    funext ⟨j, hj⟩; rw [Set.mem_singleton_iff] at hj; subst hj; rfl
  constructor
  · rw [inner_onRun, ite_eq_left (by simp [Fin.forall_fin_two]), h, h]
  · rw [inner_onRun, ite_eq_right (by simp [Fin.forall_fin_two])]

end CftAnyons
