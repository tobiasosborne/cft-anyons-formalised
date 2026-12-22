/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.ProtectedBand.Common
public import Mathlib.Algebra.Lie.OfAssociative


/-! # The protected-band commutator identity -/

@[expose] public section

open scoped TensorProduct InnerProductSpace
open ContinuousLinearMap TensorProduct NormedSpace

namespace CftAnyons.ReturnRegister

variable {a b : ℝ} {φ : ℝ → ℂ} {n : ℕ} (S : ReturnRegister a b φ n)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

local instance : CompleteSpace (E ⊗[ℂ] S.space) := FiniteDimensional.completeSpace ℂ _

local notation "Vₑ" =>
  (flip (TensorProduct.mkL ℂ E (ReturnRegister.space S))) (ReturnRegister.e S)
local notation "p" => Submodule.starProjection (ℂ ∙ ReturnRegister.e S)
local notation "Op" => E →L[ℂ] E
local notation "RegOp" => (ReturnRegister.space S) →L[ℂ] (ReturnRegister.space S)
local notation "U[" T "," t "]" => exp ((Complex.I * (↑(t : ℝ) : ℂ)) • T)

private theorem inner_exp_protected (P D X Y : Op) (hP : IsStarProjection P)
    (hPD : P * D * P = D) (t : ℝ) :
    (Vₑ).adjoint ∘L (mapL X (1 : RegOp) * U[S.hamiltonian P D, t] * mapL Y (1 : RegOp)) ∘L Vₑ =
      X * (P * U[D, t] + φ t • (1 - P)) * Y := by
  rw [S.exp_hamiltonian_three_terms P D hP hPD]
  simp only [mul_add, add_mul, ← mapL_mul, one_mul, mul_one, add_comp, comp_add,
    S.adjoint_band_inclusion_comp_mapL, S.amplitude, S.exp_register_one_apply_e]
  have he : ⟪S.e, S.e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, S.norm_e]; simp
  have hp : p S.e = S.e := Submodule.starProjection_eq_self_iff.mpr
    (Submodule.mem_span_singleton_self S.e)
  rw [hp, he]
  simp only [one_smul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  abel

section Regroup

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
  [NormedSpace ℂ G]

private theorem regroup_left (J : G →L[ℂ] F) (Q A B C D : G →L[ℂ] G) (V : F →L[ℂ] G) :
    J ∘L Q ∘L (A * B * C * D) ∘L Q ∘L V = (J ∘L Q ∘L A) ∘L (B * C * D) ∘L (Q ∘L V) := rfl

private theorem regroup_right (J : G →L[ℂ] F) (Q A B C D : G →L[ℂ] G) (V : F →L[ℂ] G) :
    J ∘L Q ∘L (A * (B * C * D)) ∘L Q ∘L V = (J ∘L Q) ∘L (A * B * C) ∘L (D ∘L Q ∘L V) := rfl

private theorem regroup_middle (J : G →L[ℂ] F) (A : F →L[ℂ] F) (M : G →L[ℂ] G)
    (V : F →L[ℂ] G) (B : F →L[ℂ] F) :
    (A ∘L J) ∘L M ∘L (V ∘L B) = A * (J ∘L M ∘L V) * B := rfl

end Regroup

/-- The excess compressed commutator is given by the two return amplitudes.
`module: protected-band.commutator` -/
theorem compression_commutator
    (P D : Op) (hP : IsStarProjection P) (_hD : 0 ≤ D) (hPD : P * D * P = D)
    (_hn : 1 ≤ n) (X Y : Op) (t : ℝ) :
    let K := S.hamiltonian P D
    let V := (TensorProduct.mkL ℂ E S.space).flip S.e
    let P₁ := mapL P (1 : RegOp)
    let Xt := U[K, t] * mapL X (1 : RegOp) * U[K, -t]
    (V.adjoint ∘L P₁ ∘L ⁅Xt, mapL Y (1 : RegOp)⁆ ∘L P₁ ∘L V) -
        ⁅U[D, t] * P * X * P * U[D, -t], P * Y * P⁆ =
      φ (-t) • (U[D, t] * P * X * (1 - P) * Y * P) -
        φ t • (P * Y * (1 - P) * X * P * U[D, -t]) := by
  let : NormedAlgebra ℚ Op := .restrictScalars ℚ ℂ _
  have hc : ∀ s : ℝ, Commute P (U[D, s]) := by
    intro s
    apply Commute.exp_right (Commute.smul_right _ _)
    exact (mul_hamiltonian_data_eq hP hPD).1.trans (mul_hamiltonian_data_eq hP hPD).2.symm
  let K := S.hamiltonian P D
  let P₁ := mapL P (1 : RegOp)
  let X₁ := mapL X (1 : RegOp)
  let Y₁ := mapL Y (1 : RegOp)
  have hl : (Vₑ).adjoint ∘L P₁ ∘L (U[K, t] * X₁ * U[K, -t] * Y₁) ∘L P₁ ∘L Vₑ =
      (P * U[D, t]) * (X * (P * U[D, -t] + φ (-t) • (1 - P)) * Y) * P := by
    dsimp only [K, P₁, X₁, Y₁]
    rw [regroup_left, S.adjoint_band_inclusion_comp_exp P D hP hPD, S.mapL_one_comp_band_inclusion, regroup_middle,
      inner_exp_protected S P D X Y hP hPD (-t)]
  have hr : (Vₑ).adjoint ∘L P₁ ∘L (Y₁ * (U[K, t] * X₁ * U[K, -t])) ∘L P₁ ∘L Vₑ =
      P * (Y * (P * U[D, t] + φ t • (1 - P)) * X) * (P * U[D, -t]) := by
    dsimp only [K, P₁, X₁, Y₁]
    rw [regroup_right, S.exp_comp_band_inclusion P D hP hPD,
      S.adjoint_band_inclusion_comp_mapL_one, regroup_middle, inner_exp_protected S P D Y X hP hPD]
  dsimp only
  rw [Ring.lie_def, Ring.lie_def, sub_comp, comp_sub, comp_sub, hl, hr]
  have slide (s : ℝ) (Z : Op) : P * (U[D, s] * Z) = U[D, s] * (P * Z) := by
    rw [← mul_assoc, (hc s).eq, mul_assoc]
  have absorb (s : ℝ) (Z : Op) : P * (U[D, s] * (P * Z)) = P * (U[D, s] * Z) := by
    rw [slide, ← mul_assoc P, hP.isIdempotentElem.eq, ← slide]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  simp only [absorb, slide]
  abel

end CftAnyons.ReturnRegister
