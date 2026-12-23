/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Results.Fermion.FockRepresentationRules
public import CftAnyons.Results.Fermion.ShaleStinespring

/-!
# Implementers of a diagonal one-parameter family are diagonal on the Fock space up to a phase

Skeleton: the statements of `fock-rotation-basis` with `sorry`, on a branch only.
-/

@[expose] public section

open ContinuousLinearMap

universe u v w

namespace CftAnyons

/-- `fock-rotation-basis.basis`. -/
theorem IsFockRep.exists_rotation_basis {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {κ : Type*} (e : HilbertBasis κ ℂ h) (ε : κ → ℝ)
    {D : ℝ → h →L[ℂ] h} (hD : ∀ x k, D x (e k) = Complex.exp (2 * Real.pi * ε k * x * Complex.I) • e k)
    {A : ℝ → unitary (F →L[ℂ] F)}
    (hA : ∀ x f, (A x : F →L[ℂ] F) * c f = c (D x f) * (A x : F →L[ℂ] F)) :
    ∃ (z : ℝ → ℂ) (b : HilbertBasis (Finset κ) ℂ F), b ∅ = Ω ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (j : H →ₗᵢ[ℂ] F), IsEvenPart c Ω j → ∀ S : Finset κ,
          (Even S.card → b S ∈ Set.range j) ∧
          (¬ Even S.card → b S ∈ (LinearMap.range j.toLinearMap)ᗮ)) ∧
      ∀ x S, (A x : F →L[ℂ] F) (b S) =
        (z x * Complex.exp (2 * Real.pi * (∑ k ∈ S, ε k : ℝ) * x * Complex.I)) • b S := by
  sorry

/-- `fock-rotation-basis.phase`. -/
theorem phase_eq_of_two_bases {I J F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis I ℂ F) (b' : HilbertBasis J ℂ F) {T : ℝ → F →L[ℂ] F} {s : ℝ} {z : ℝ → ℂ}
    {E : I → ℝ} {E' : J → ℝ} (hE : ∀ i, 0 ≤ E i) (hE' : ∀ j, 0 ≤ E' j)
    {i₀ : I} (hi₀ : E i₀ = 0) {j₀ : J} (hj₀ : E' j₀ = 0)
    (hT : ∀ x i, T x (b i) = Complex.exp (2 * Real.pi * (s + E i) * x * Complex.I) • b i)
    (hT' : ∀ x j, T x (b' j) = (z x * Complex.exp (2 * Real.pi * E' j * x * Complex.I)) • b' j) (x : ℝ) :
    z x = Complex.exp (2 * Real.pi * s * x * Complex.I) := by
  sorry

end CftAnyons
