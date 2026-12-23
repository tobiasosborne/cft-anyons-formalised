/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Nets.MajoranaEvenNet
import CftAnyons.Results.Nets.MajoranaOneParticle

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
`module: product-correlations.correlated` -/
theorem CircleNet.exists_covariance_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {I J : ProperArc}
    (hIJ : Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)))
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hJ : ∃ b ∈ A.algebras J, ∀ z : ℂ, b ≠ z • 1) :
    ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras J,
      ⟪A.vacuum, a (b A.vacuum)⟫_ℂ ≠ ⟪A.vacuum, a A.vacuum⟫_ℂ * ⟪A.vacuum, b A.vacuum⟫_ℂ := by
  by_contra! h
  obtain ⟨b, hb, hne⟩ := hJ
  set β : ℂ := ⟪A.vacuum, b A.vacuum⟫_ℂ with hβ
  -- the vector `b Ω - β Ω` is orthogonal to the dense set of the vectors `a Ω`
  have hbΩ : b A.vacuum = β • A.vacuum := by
    refine hcyc.eq_of_inner_right (𝕜 := ℂ) ?_
    rintro _ ⟨a, ha, rfl⟩
    have h1 := h (star a) (star_mem ha) b hb
    rw [star_eq_adjoint, adjoint_inner_right, adjoint_inner_right] at h1
    rw [h1, inner_smul_right, mul_comm]
  refine hne β (ContinuousLinearMap.ext fun ξ ↦ ?_)
  refine congrFun (Continuous.ext_on hcyc b.continuous
    (β • (1 : H →L[ℂ] H)).continuous ?_) ξ
  rintro _ ⟨a, ha, rfl⟩
  have h2 : a (b A.vacuum) = b (a A.vacuum) :=
    congrArg (fun T : H →L[ℂ] H ↦ T A.vacuum) (A.locality hIJ a ha b hb).eq
  rw [hbΩ, map_smul] at h2
  exact h2.symm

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
  rw [hA]
  refine ⟨dense_evenAlgebra_vacuum hc hj ?_ hΩ, ?_⟩
  · obtain ⟨V, hV⟩ := exists_standardSubspace_majoranaSpace (S := (I : Set (OnePoint ℝ)))
      (I.isOpen.interior_eq.symm ▸ I.isConnected.nonempty) I.property.2.2
    rw [← hV]
    exact V.dense_span
  · obtain ⟨a, ha, b, hb, hab⟩ := exists_not_commute_evenAlgebra_majoranaSpace hc hj I
    refine ⟨a, ha, fun z hz ↦ hab ?_⟩
    rw [hz]
    exact (Commute.one_left b).smul_left z

end CftAnyons
