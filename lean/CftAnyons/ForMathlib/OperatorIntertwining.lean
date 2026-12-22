/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Isometries and intertwining relations carried along by a unitary

An operator `F` with `F† F = 1` stays an isometry after an operator `P` with `P† P = 1`, in
particular after the image of a unitary under a representation. Conjugation by `P` carries an
intertwining relation of `F` to one of `P F`.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- An operator with `V† V = 1` is a linear isometry. -/
theorem exists_linearIsometry [CompleteSpace K] (V : H →L[ℂ] K) (hV : V.adjoint ∘L V = 1) :
    ∃ W : H →ₗᵢ[ℂ] K, W.toContinuousLinearMap = V :=
  ⟨⟨V.toLinearMap, (V.norm_map_iff_adjoint_comp_self).2 hV⟩, rfl⟩

/-- A composition of isometries is an isometry. -/
theorem adjoint_comp_self_comp [CompleteSpace K] {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] {P : H →L[ℂ] L} {F : K →L[ℂ] H}
    (hP : P.adjoint ∘L P = 1) (hF : F.adjoint ∘L F = 1) :
    (P ∘L F).adjoint ∘L (P ∘L F) = 1 := by
  rw [adjoint_comp]
  calc
    _ = F.adjoint ∘L (P.adjoint ∘L P) ∘L F := rfl
    _ = _ := by rw [hP]; exact hF

/-- Conjugation by an operator with `P† P = 1` carries an intertwining relation along. -/
theorem conj_intertwine {P A A' : H →L[ℂ] H} {F : K →L[ℂ] H} {T : K →L[ℂ] K}
    (hA' : A' = P ∘L A ∘L P.adjoint) (hP : P.adjoint ∘L P = 1) (hF : A ∘L F = F ∘L T) :
    A' ∘L (P ∘L F) = (P ∘L F) ∘L T := by
  calc
    _ = P ∘L A ∘L (P.adjoint ∘L P) ∘L F := by rw [hA']; rfl
    _ = P ∘L (A ∘L F) := by rw [hP]; rfl
    _ = _ := by rw [hF]; rfl

/-- The intertwining relation of `conj_intertwine` for an isometry. -/
theorem conj_intertwine_isometry {P A A' : H →L[ℂ] H} {F : K →L[ℂ] H} {T : K →L[ℂ] K}
    (hA' : A' = P ∘L A ∘L P.adjoint) (hP : P.adjoint ∘L P = 1) (hF : A ∘L F = F ∘L T)
    {V : K →ₗᵢ[ℂ] H} (hV : V.toContinuousLinearMap = P ∘L F) :
    A' ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L T := by
  rw [hV]
  exact conj_intertwine hA' hP hF

end ContinuousLinearMap

namespace StarAlgHom

variable {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The image of a conjugate under a representation. -/
theorem map_conj_adjoint (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a b : A) :
    π (a * b * star a) = π a ∘L π b ∘L (π a).adjoint := by
  rw [map_mul, map_mul, map_star]
  rfl

/-- The image of a unitary under a representation is an isometry. -/
theorem adjoint_comp_self_of_mem_unitary (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {u : A} (hu : u ∈ unitary A) :
    (π u).adjoint ∘L π u = 1 := by
  change star (π u) * π u = 1
  rw [← map_star, ← map_mul, (Unitary.mem_iff.1 hu).1, map_one]

end StarAlgHom

/-- Every unitary is the image of a unitary under a star isomorphism. -/
theorem StarAlgEquiv.exists_unitary_apply_eq {R A B : Type*} [CommSemiring R] [Semiring A]
    [StarRing A] [Algebra R A] [Semiring B] [StarRing B] [Algebra R B] (e : A ≃⋆ₐ[R] B) {b : B}
    (hb : b ∈ unitary B) : ∃ a : unitary A, e a = b :=
  ⟨⟨e.symm b, Unitary.map_mem e.symm hb⟩, e.apply_symm_apply b⟩
