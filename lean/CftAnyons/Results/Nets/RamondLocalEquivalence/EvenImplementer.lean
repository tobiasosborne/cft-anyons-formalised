/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fermion.ImplementerContinuity
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.ShaleStinespring
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-!
# An even unitary for the products of two fields

Let `R` be a real-linear isometry between two one-particle spaces with a Hilbert–Schmidt antilinear
part. Its implementer may exchange the even and the odd parts. Then its product with the field of a
unit vector `g` respects them. It changes the sign of the fields that are orthogonal to `g`, and not
of the products of two of them.
-/

@[expose] public section

open scoped ClosedSubmodule

namespace CftAnyons.IsFockRep

/-- Let `R` have a Hilbert–Schmidt antilinear part and let `g` be a unit vector. There is a unitary
`U` that maps the even part onto the even part and carries the product of two fields `c x` and
`c x'` to that of `c₂ (R x)` and `c₂ (R x')`, if `x` and `x'` are orthogonal to `g` for the real
inner product.
Auxiliary to `module: ramond-local-equivalence.unitary` -/
theorem exists_even_implementer {h h₂ F F₂ H H₂ : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₂ : H₂ →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂)
    (R : h ≃ₗᵢ[ℝ] h₂) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) {g : h}
    (hg : ‖g‖ = 1) :
    ∃ (U : F ≃ₗᵢ[ℂ] F₂) (V : H ≃ₗᵢ[ℂ] H₂), (∀ z, j₂ (V z) = U (j z)) ∧
      ∀ x x', (inner ℂ g x).re = 0 → (inner ℂ g x').re = 0 →
        ∀ ξ, U (c x (c x' ξ)) = c₂ (R x) (c₂ (R x') (U ξ)) := by
  obtain ⟨U, hU⟩ := hc.exists_implementer hc₂ R e hR
  obtain ⟨V, hV⟩ | hodd := hc.even_or_odd hc₂ hj hj₂ U hU
  · exact ⟨U, V, hV, fun x x' _ _ ξ ↦ by rw [hU, hU]⟩
  -- The field of `g` is a unitary `G`.
  have hgg (ξ : F) : c g (c g ξ) = ξ := by simpa [hg] using DFunLike.congr_fun (hc.mul_self g) ξ
  let G : F ≃ₗᵢ[ℂ] F := (LinearEquiv.ofInvolutive (c g : F →ₗ[ℂ] F) hgg).isometryOfInner
    fun ξ η ↦ ((hc.isSelfAdjoint g).isSymmetric ξ (c g η)).trans (congrArg (inner ℂ ξ) (hgg η))
  have hG (ξ : F) : G ξ = c g ξ := rfl
  have hanti (x : h) (ξ : F) :
      c g (c x ξ) = ((2 * (inner ℂ g x).re : ℝ) : ℂ) • ξ - c x (c g ξ) :=
    eq_sub_of_add_eq (DFunLike.congr_fun (hc.anticomm g x) ξ)
  -- It implements the reflection in the line of `g`.
  have : (Submodule.span ℝ {g}).HasOrthogonalProjection := inferInstance
  let r : h ≃ₗᵢ[ℝ] h := (Submodule.span ℝ {g}).reflection
  have hr (x : h) : r x = (2 * (inner ℂ g x).re) • g - x := by
    simp only [r, Submodule.reflection_singleton_apply, hg]
    rw [ClosedSubmodule.inner_real_eq_re_inner]
    simp [mul_smul, two_smul]
  have hU' (x : h) (ξ : F) : (G.trans U) (c x ξ) = c₂ ((r.trans R) x) ((G.trans U) ξ) := by
    have h : c (r x) (c g ξ) = (2 * (inner ℂ g x).re) • ξ - c x (c g ξ) := by
      rw [hr, map_sub, map_smul]
      exact congrArg (· - c x (c g ξ)) (congrArg ((2 * (inner ℂ g x).re) • ·) (hgg ξ))
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply, ← hU, hG, hG, hanti, h, Complex.coe_smul]
  obtain ⟨V, hV⟩ | hodd' := hc.even_or_odd hc₂ hj hj₂ (G.trans U) hU'
  · refine ⟨G.trans U, V, hV, fun x x' hx hx' ξ ↦ ?_⟩
    have hsign {x : h} (hx : (inner ℂ g x).re = 0) (ξ : F) :
        G (c x ξ) = -c x (G ξ) := by simp [hG, hanti, hx]
    simp only [LinearIsometryEquiv.trans_apply, hsign hx, hsign hx', map_neg, neg_neg, hU]
  -- `G.trans U` maps the vacuum into the even part and into its orthogonal complement.
  · obtain ⟨P, -, -, hPΩ, hP⟩ := hc₂.exists_parity
    have hrange := hc₂.mem_range_iff hj₂ hPΩ hP
    obtain ⟨z, hz⟩ := hj.vacuum_mem_range
    have h₁ : P (U (j z)) = -U (j z) := (hrange _).2.1 fun _ ⟨y, hy⟩ ↦ hy ▸ hodd z y
    have h₂ : (G.trans U) (j z) = c₂ (R g) (U (j z)) := hU g (j z)
    obtain ⟨y, hy⟩ : (G.trans U) (j z) ∈ Set.range j₂ := (hrange _).1.2 <| by
      have h₄ : P (c₂ (R g) (U (j z))) = -c₂ (R g) (P (U (j z))) := DFunLike.congr_fun (hP _) _
      rw [h₂, h₄, h₁, map_neg, neg_neg]
    have h₃ := hodd' z y
    rw [hy, inner_self_eq_zero, LinearIsometryEquiv.map_eq_zero_iff, hz] at h₃
    exact absurd hc.norm_vacuum (by simp [h₃])

/-- Let `S` be a real-linear isometry between two one-particle spaces with a Hilbert–Schmidt
antilinear part, and let `X` be a set of vectors that are orthogonal to a unit vector `g` for the
real inner product. There is a unitary `W` between the even parts that carries the product of the
fields of `S x` and `S x'` to that of the fields of `x` and `x'` for all `x` and `x'` in `X`.
Auxiliary to `module: ramond-local-equivalence.unitary` -/
theorem exists_even_localisation {h h₂ F F₂ H H₂ : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₂ : H₂ →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂)
    (S : h ≃ₗᵢ[ℝ] h₂) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hS : Summable fun i ↦ ‖S (e i) + Complex.I • S (Complex.I • e i)‖ ^ 2) {g : h}
    (hg : ‖g‖ = 1) {X : Set h} (hX : ∀ x ∈ X, (inner ℂ g x).re = 0) :
    ∃ W : H₂ ≃ₗᵢ[ℂ] H, ∀ x ∈ X, ∀ x' ∈ X, ∀ ξ η, j₂ η = c₂ (S x) (c₂ (S x') (j₂ ξ)) →
      j (W η) = c x (c x' (j (W ξ))) := by
  obtain ⟨U, V, hV, hU⟩ := hc.exists_even_implementer hc₂ hj hj₂ S e hS hg
  refine ⟨V.symm, fun x hx x' hx' ξ η h ↦ U.injective ?_⟩
  rw [← hV, V.apply_symm_apply, h, hU x x' (hX x hx) (hX x' hx'), ← hV, V.apply_symm_apply]

end CftAnyons.IsFockRep
