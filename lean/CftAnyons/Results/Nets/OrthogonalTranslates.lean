/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# An operator with orthogonal translates under a finite group

Skeleton: statements only.
-/

@[expose] public section

open Set

namespace CftAnyons

/-- Open. `module: orthogonal-translates.projection` -/
theorem VonNeumannAlgebra.exists_isStarProjection_norm_mul_conj_lt_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H)
    (u : unitary (H →L[ℂ] H))
    (hu : ∀ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ M)
    (hne : ∃ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ≠ a) :
    ∃ f ∈ M, IsStarProjection f ∧ f ≠ 0 ∧
      ‖f * ((u : H →L[ℂ] H) * f * star (u : H →L[ℂ] H))‖ < 1 := by
  sorry

/-- Open. `module: orthogonal-translates.correct` -/
theorem VonNeumannAlgebra.exists_orthogonal_translates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H)
    (G : Subgroup (unitary (H →L[ℂ] H))) [Finite G]
    (hG : ∀ u ∈ G, ∀ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ M)
    {f : H →L[ℂ] H} (hf : f ∈ M) (hf' : IsStarProjection f)
    (hsmall : ∀ u ∈ G, u ≠ 1 →
      Nat.card G * ‖f * ((u : H →L[ℂ] H) * f * star (u : H →L[ℂ] H))‖ < 1) :
    ∃ ψ ∈ M, star ψ * ψ = f ∧ ∀ u ∈ G, u ≠ 1 →
      star ψ * ((u : H →L[ℂ] H) * ψ * star (u : H →L[ℂ] H)) = 0 := by
  sorry

end CftAnyons
