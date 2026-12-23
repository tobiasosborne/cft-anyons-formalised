/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The parity of one summand on the even part, and conjugation by two fields -/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- **The half parity.** A real-linear isometry `R` of `h` onto `h ⊕ h` with square summable defect
gives a self-adjoint unitary `v` on the even part that commutes with the products of two fields from
one summand and anticommutes with the products of two fields from different summands.
`module: half-parity.parity` -/
theorem IsFockRep.exists_halfParity (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (R : h ≃ₗᵢ[ℝ] WithLp 2 (h × h)) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) :
    ∃ v : H →L[ℂ] H, star v = v ∧ v * v = 1 ∧
      (∀ f g, (R f).fst = 0 → (R g).fst = 0 → Commute v
        (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap)) ∧
      (∀ f g, (R f).snd = 0 → (R g).snd = 0 → Commute v
        (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap)) ∧
      ∀ f g, (R f).fst = 0 → (R g).snd = 0 →
        v * (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) =
          -((adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) * v) := by
  sorry

/-- The product `w` of the fields of two unit vectors, one from each of two real orthogonal sets
`V`, `W`, is unitary on the even part, and conjugation by it maps the commutants of the even
algebras of `V` and of `W` into themselves. `module: half-parity.conjugation` -/
theorem IsFockRep.conj_mem_evenAlgebra_commutant (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {V W : Set h} (hVW : ∀ f ∈ V, ∀ g ∈ W, (inner ℂ f g).re = 0) {f₀ g₀ : h} (hf₀ : f₀ ∈ V)
    (hg₀ : g₀ ∈ W) (hf : ‖f₀‖ = 1) (hg : ‖g₀‖ = 1) {w : H →L[ℂ] H}
    (hw : w = adjoint j.toContinuousLinearMap ∘L (c f₀ * c g₀) ∘L j.toContinuousLinearMap) :
    w ∈ unitary (H →L[ℂ] H) ∧
      (∀ x ∈ (evenAlgebra c j V).commutant, w * x * star w ∈ (evenAlgebra c j V).commutant) ∧
      ∀ x ∈ (evenAlgebra c j W).commutant, w * x * star w ∈ (evenAlgebra c j W).commutant := by
  sorry

end CftAnyons
