/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace

/-!
# Correlations between disjoint arcs in a vacuum

If the vacuum of a net is cyclic for the algebra of an arc, and the algebra of a disjoint arc has an
element that is not a multiple of the identity, then the vacuum is not a product state for the two
algebras. The even part of the real free fermion satisfies both hypotheses for every arc.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

/-- If the vacuum is cyclic for the algebra of an arc and the algebra of a disjoint arc is not
scalar, some pair of operators in the two arcs is correlated in the vacuum.
`module: product-correlations.covariance` -/
theorem CircleNet.exists_covariance_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {I J : ProperArc}
    (hIJ : Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)))
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hJ : ∃ b ∈ A.algebras J, ∀ z : ℂ, b ≠ z • 1) :
    ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras J,
      ⟪A.vacuum, a (b A.vacuum)⟫_ℂ ≠ ⟪A.vacuum, a A.vacuum⟫_ℂ * ⟪A.vacuum, b A.vacuum⟫_ℂ := by
  sorry

/-- The even part of the real free fermion satisfies both hypotheses for every arc.
`module: product-correlations.fermion` -/
theorem majorana_cyclic_and_nonscalar
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    (hΩ : j A.vacuum = Ω) (I : ProperArc) :
    Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))) ∧
      ∃ b ∈ A.algebras I, ∀ z : ℂ, b ≠ z • 1 := by
  sorry

end CftAnyons
