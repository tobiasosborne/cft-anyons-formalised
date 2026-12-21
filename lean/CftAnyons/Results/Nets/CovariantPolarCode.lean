/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.NearIdentitySquareRoot

/-! # The polar correction of a truncated code is a covariant partial isometry close to the code

Module `covariant-polar-code`.
-/

@[expose] public section

namespace CftAnyons

open scoped InnerProduct
open ContinuousLinearMap

/-- `module: covariant-polar-code.polar` -/
theorem exists_covariant_polar_code {H 𝒟 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] (𝒯 : H →L[ℂ]
    𝒟) (h𝒯 : 𝒯† ∘L 𝒯 = 1) (P : H →L[ℂ] H) (hP : IsStarProjection P) (Q : 𝒟 →L[ℂ] 𝒟) (hQ :
    IsStarProjection Q) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1) (hQ𝒯 : ‖(1 - Q) ∘L 𝒯 ∘L P‖ ≤ ε) (R : H
    →L[ℂ] H) (S : 𝒟 →L[ℂ] 𝒟) (hR : R ∈ unitary (H →L[ℂ] H)) (hS : S ∈ unitary (𝒟 →L[ℂ] 𝒟)) (hS𝒯 : S
    ∘L 𝒯 = 𝒯 ∘L R) (hRP : R ∘L P = P ∘L R) (hSQ : S ∘L Q = Q ∘L S) : ∃ T : H →L[ℂ] 𝒟, T† ∘L T = P ∧
    Q ∘L T = T ∧ S ∘L T = T ∘L R ∧ ‖T - 𝒯 ∘L P‖ ≤ ε + ε ^ 2 := by
  let U := 𝒯 ∘L P
  let M := Q ∘L U
  let W := (1 - Q) ∘L U
  have hPP : P ∘L P = P := hP.isIdempotentElem.eq
  have hQQ : Q ∘L Q = Q := hQ.isIdempotentElem.eq
  have hU : U† ∘L U = P := by
    change (𝒯 ∘L P)† ∘L (𝒯 ∘L P) = P
    rw [adjoint_comp, hP.isSelfAdjoint.adjoint_eq, comp_assoc,
      ← comp_assoc (𝒯†) 𝒯 P, h𝒯, one_def, id_comp, hPP]
  have hGram : M† ∘L M = P - W† ∘L W := by
    rw [eq_sub_iff_add_eq]
    exact (adjoint_comp_projection_gram_add U Q hQ).trans hU
  have hWP : W ∘L P = W := by simp only [W, U, comp_assoc, hPP]
  obtain ⟨C, hT, hcomm, hclose⟩ :=
    exists_polar_correction M W P hP hWP hGram ε hε hε1 (by simpa only [W, U] using hQ𝒯)
  have hSU : S ∘L U = U ∘L R := by
    change S ∘L (𝒯 ∘L P) = (𝒯 ∘L P) ∘L R
    rw [← comp_assoc S 𝒯 P, hS𝒯, comp_assoc, hRP, ← comp_assoc]
  have hintertwine (A : 𝒟 →L[ℂ] 𝒟) (hSA : S * A = A * S) :
      S ∘L (A ∘L U) = (A ∘L U) ∘L R := by
    change S ∘L A = A ∘L S at hSA
    rw [← comp_assoc S A U, hSA, comp_assoc, hSU, ← comp_assoc]
  have hSM : S ∘L M = M ∘L R := hintertwine Q hSQ
  have hSW : S ∘L W = W ∘L R :=
    hintertwine (1 - Q) (by
      rw [mul_sub, sub_mul, mul_one, one_mul]
      exact congrArg (S - ·) hSQ)
  have hR₁ : R ∘L R† = 1 := Unitary.mul_star_self_of_mem hR
  have hS₁ : S† ∘L S = 1 := Unitary.star_mul_self_of_mem hS
  have hWa : W† ∘L S† = R† ∘L W† := by
    simpa only [adjoint_comp] using congrArg adjoint hSW
  have hRW : R ∘L W† = W† ∘L S := by
    calc
      R ∘L W† = R ∘L ((W† ∘L S†) ∘L S) := by
        rw [comp_assoc (W†), hS₁, one_def, comp_id]
      _ = W† ∘L S := by rw [hWa, ← comp_assoc R, ← comp_assoc R, hR₁, one_def, id_comp]
  have hWR : Commute (W† ∘L W) R := by
    change (W† ∘L W) ∘L R = R ∘L (W† ∘L W)
    rw [comp_assoc, ← hSW, ← comp_assoc, ← comp_assoc R, hRW]
  have hCR : C ∘L R = R ∘L C := (hcomm R hWR).eq
  refine ⟨M ∘L C, hT, ?_, ?_, ?_⟩
  · simp only [M, ← comp_assoc, hQQ]
  · rw [← comp_assoc, hSM, comp_assoc, ← hCR, ← comp_assoc]
  · have hMU : M - U = -W := by
      change Q ∘L U - U = -((1 - Q) ∘L U)
      rw [sub_comp, one_def, id_comp, neg_sub]
    change ‖M ∘L C - U‖ ≤ ε + ε ^ 2
    rw [← sub_add_sub_cancel (M ∘L C) M U, hMU]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, add_comm ε]
    exact add_le_add hclose hQ𝒯

end CftAnyons
