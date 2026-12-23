/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.SplitProperty
import CftAnyons.ForMathlib.CountableIsometries
import CftAnyons.Results.Nets.OrthogonalTranslates
import CftAnyons.Results.Nets.ReehSchlieder
import CftAnyons.Results.Nets.SplitArcAlgebras

/-!
# Isometries with orthogonal translates in every arc algebra

Let `G` be a finite symmetry group of a local Möbius-covariant net with the split property. Every arc
algebra contains an isometry `ψ` whose translates under `G` have mutually orthogonal ranges. Hence
the members of `G` are linearly independent, and the space of all vectors embeds into the space of the
invariant ones by an isometry that intertwines the invariant operators localised elsewhere.

The proof uses no modular theory. The vacuum is cyclic for every arc algebra, so every `u ≠ 1` in `G`
moves some projection of an arc algebra, and Möbius covariance makes the size of the movement
independent of the arc. The product of such projections in many disjoint arcs is not zero, by the
split property, and is moved almost to an orthogonal one by every `u ≠ 1`. A correction makes the
translates orthogonal, and the projection has infinite rank in a type I factor.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let `G` be a finite symmetry group of a local Möbius-covariant net with the split property. Every
arc algebra contains an isometry `ψ` whose translates `u * ψ * star u` have mutually orthogonal
ranges: `star ψ * (u * ψ * star u) = 0` for `u ≠ 1` in `G`. `module: charged-isometries.exists` -/
theorem LocalMobiusNet.IsSymmetryGroup.exists_charged_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))}
    [TopologicalSpace.SeparableSpace H]
    [Finite G] (hG : A.IsSymmetryGroup G) (hs : A.toCircleNet.HasSplitProperty) (I : ProperArc) :
    ∃ ψ ∈ A.algebras I, star ψ * ψ = 1 ∧ ∀ u ∈ G, u ≠ 1 →
      star ψ * ((u : H →L[ℂ] H) * ψ * star (u : H →L[ℂ] H)) = 0 := by
  sorry

/-! ### Two consequences -/

/-- The isometries `u * ψ` have mutually orthogonal ranges. -/
private theorem star_mul_mul_mul_eq_ite {G : Subgroup (unitary (H →L[ℂ] H))} [DecidableEq G]
    {ψ : H →L[ℂ] H} (h₁ : star ψ * ψ = 1)
    (h₂ : ∀ u ∈ G, u ≠ 1 → star ψ * ((u : H →L[ℂ] H) * ψ * star (u : H →L[ℂ] H)) = 0) (v u : G) :
    star ((v : unitary (H →L[ℂ] H)) * ψ) * ((u : unitary (H →L[ℂ] H)) * ψ : H →L[ℂ] H) =
      if v = u then 1 else 0 := by
  split_ifs with h
  · rw [h, star_mul, mul_assoc, ← mul_assoc (star _) _ ψ, Unitary.star_mul_self_of_mem u.1.2,
      one_mul, h₁]
  · have h₃ := h₂ (v⁻¹ * u : G) (v⁻¹ * u).2 fun h' ↦
      h (inv_mul_eq_one.1 (Subtype.ext h' : v⁻¹ * u = 1))
    have h₄ : (((v⁻¹ * u : G) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
        star ((v : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * (u : unitary (H →L[ℂ] H)) := rfl
    have h₅ := congr($h₃ * (((v⁻¹ * u : G) : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
    rw [mul_assoc, mul_assoc _ (star _) _, Unitary.star_mul_self_of_mem (v⁻¹ * u).1.2, mul_one,
      zero_mul, h₄] at h₅
    rw [star_mul, mul_assoc, ← h₅, mul_assoc]

/-- Let `j` be an isometry onto the vectors that are invariant under a finite symmetry group `G` of
a local Möbius-covariant net with the split property. For every arc there is an isometry `S` of the
whole space into the space of invariant vectors that intertwines every operator that commutes with
the algebra of the arc and with `G`. `module: charged-isometries.absorb` -/
theorem LocalMobiusNet.IsSymmetryGroup.exists_isometry_to_fixed {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    [TopologicalSpace.SeparableSpace H] [Finite G] (hG : A.IsSymmetryGroup G)
    (hs : A.toCircleNet.HasSplitProperty)
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) (I : ProperArc) :
    ∃ S : H →ₗᵢ[ℂ] K, ∀ b ∈ (A.algebras I).commutant, (∀ u ∈ G, Commute b (u : H →L[ℂ] H)) →
      ∀ ξ, j (S (b ξ)) = b (j (S ξ)) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨ψ, hψ, h₁, h₂⟩ := hG.exists_charged_isometry hs I
  let Q : H →L[ℂ] H := ∑ u : G, (u : unitary (H →L[ℂ] H)) * ψ
  have hQ : star Q * Q = (Fintype.card G : ℂ) • 1 := by
    simp only [Q, star_sum, Finset.sum_mul_sum, star_mul_mul_mul_eq_ite h₁ h₂, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hcard : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  let c : ℝ := (√(Fintype.card G))⁻¹
  have hc : c * c * Fintype.card G = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hcard.le, inv_mul_cancel₀ hcard.ne']
  let R : H →L[ℂ] H := (c : ℂ) • Q
  have hR : star R * R = 1 := by
    rw [star_smul, smul_mul_smul_comm, hQ, smul_smul, RCLike.star_def, Complex.conj_ofReal]
    rw [show (c : ℂ) * c * Fintype.card G = 1 by exact_mod_cast congrArg (Complex.ofReal) hc,
      one_smul]
  have hRn (ξ : H) : ‖R ξ‖ = ‖ξ‖ := by
    have : (‖R ξ‖ : ℝ) ^ 2 = ‖ξ‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_right, ← star_eq_adjoint,
        ← mul_apply_eq_comp, hR, one_apply_eq_self, inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have hRj (ξ : H) : R ξ ∈ LinearMap.range j.toLinearMap := by
    change R ξ ∈ range j
    rw [hj]
    intro u hu
    have : (u : H →L[ℂ] H) * Q = Q := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨u, hu⟩ : G)) _ _ fun v ↦ (mul_assoc _ _ _).symm
    rw [← mul_apply_eq_comp, mul_smul_comm, this]
  let S : H →ₗᵢ[ℂ] K := j.equivRange.symm.toLinearIsometry.comp
    ⟨R.toLinearMap.codRestrict _ hRj, hRn⟩
  have hS (ξ : H) : j (S ξ) = R ξ :=
    congrArg Subtype.val (j.equivRange.apply_symm_apply ⟨R ξ, hRj ξ⟩)
  refine ⟨S, fun b hb hbG ξ ↦ ?_⟩
  have hbR : R * b = b * R := by
    simp only [R, Q, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [mul_assoc, VonNeumannAlgebra.mem_commutant_iff.1 hb ψ hψ, ← mul_assoc, ← mul_assoc,
      (hbG u u.2).eq]
  rw [hS, hS]
  exact congr($hbR ξ)

/-- The members of a finite symmetry group of a local Möbius-covariant net with the split property
are linearly independent operators. `module: charged-isometries.independent` -/
theorem LocalMobiusNet.IsSymmetryGroup.linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))}
    [TopologicalSpace.SeparableSpace H]
    [Finite G] (hG : A.IsSymmetryGroup G) (hs : A.toCircleNet.HasSplitProperty) :
    LinearIndependent ℂ fun u : G ↦ ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨ψ, -, h₁, h₂⟩ := hG.exists_charged_isometry hs (Classical.arbitrary _)
  refine Fintype.linearIndependent_iff.2 fun c hc v ↦ ?_
  have h : star ((v : unitary (H →L[ℂ] H)) * ψ) *
      ((∑ u : G, c u • ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) * ψ) = c v • 1 := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      star_mul_mul_mul_eq_ite h₁ h₂, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [hc, zero_mul, mul_zero] at h
  have h₃ : c v • A.vacuum = 0 := congr($h.symm A.vacuum)
  refine (smul_eq_zero.1 h₃).resolve_right fun h₀ ↦ ?_
  have := A.vacuum_norm
  rw [h₀, norm_zero] at this
  exact zero_ne_one this

end CftAnyons
