/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import CftAnyons.ForMathlib.InvariantVectors
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The commutant of the fixed points on the invariant vectors

A finite group `G` of unitaries normalises a von Neumann algebra `M` and fixes a vector `Ω` that is
cyclic for `M`. The isometry `j` identifies a Hilbert space `K` with the invariant vectors. An
operator `T` on `K` commutes with the restrictions to `K` of the fixed points of `M` if and only if
it is the restriction of an operator that commutes with `M` and with `G`.

For `x ∈ M` the compression `j† x j` is the restriction of the average of `x` over `G`. So `T`
commutes with all compressions, and `x Ω ↦ x (j T ω)`, with `j ω = Ω`, extends to a bounded operator
on `H`, which commutes with `M` and with `G` and restricts to `T`.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- If `T` commutes with the compression of `x* x` to `K`, then `‖x j T ω‖ ≤ ‖T‖ ‖x j ω‖`. -/
private theorem norm_apply_le {T : K →L[ℂ] K} {y : K →L[ℂ] H} (h : Commute (adjoint y ∘L y) T)
    (ω : K) : ‖y (T ω)‖ ≤ ‖T‖ * ‖y ω‖ := by
  have hpos : 0 ≤ adjoint y ∘L y := nonneg_iff_isPositive.2 (isPositive_adjoint_comp_self y)
  set r := CFC.sqrt (adjoint y ∘L y)
  have hr : r * r = adjoint y ∘L y := CFC.sqrt_mul_sqrt_self _ hpos
  have hrs : adjoint r = r := (CFC.sqrt_nonneg _).isSelfAdjoint.adjoint_eq
  have hrT : Commute r T := h.cfcₙ_nnreal _
  have key (ξ : K) : ‖y ξ‖ = ‖r ξ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), apply_norm_sq_eq_inner_adjoint_left (𝕜 := ℂ),
      apply_norm_sq_eq_inner_adjoint_left (𝕜 := ℂ), hrs, ← hr]
    rfl
  rw [key, key, ← mul_apply_eq_comp, hrT.eq, mul_apply_eq_comp]
  exact T.le_opNorm _

/-- Let `Ω` be a cyclic vector of the von Neumann algebra `M`, and `G` a finite group of unitaries
that normalises `M` and fixes `Ω`. An operator `T` on the space `K` of the invariant vectors
commutes with the restrictions to `K` of the elements of `M` that commute with `G` if and only if it
is the restriction of an element of the commutant of `M` that commutes with `G`.
`module: fixed-point-commutant.main` -/
theorem commute_fixedPoints_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M : Set (H →L[ℂ] H))))
    (G : Subgroup (unitary (H →L[ℂ] H))) [Finite G]
    (hG : ∀ u ∈ G, ∀ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ M)
    (hGΩ : ∀ u ∈ G, (u : H →L[ℂ] H) Ω = Ω)
    (j : K →ₗᵢ[ℂ] H) (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) (T : K →L[ℂ] K) :
    (∀ (S : K →L[ℂ] K), ∀ a ∈ M, (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) →
      (∀ ξ, j (S ξ) = a (j ξ)) → Commute S T) ↔
    ∃ b ∈ M.commutant, (∀ u ∈ G, Commute b (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = b (j ξ) := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb, _, hTb⟩ S a ha _ hSa ↦ ?_⟩
  · obtain ⟨ω, rfl⟩ : Ω ∈ range j := by rw [hj]; exact hGΩ
    let J := j.toContinuousLinearMap
    -- `T` commutes with every compression
    have hcomp : ∀ x ∈ M, ∀ ξ, adjoint J (x (j (T ξ))) = T (adjoint J (x (j ξ))) := by
      intro x hx ξ
      obtain ⟨e, he, heG, hxe⟩ := LinearIsometry.exists_mem_commute_apply_adjoint_apply hG hj hx
      exact DFunLike.congr_fun (h (adjoint J ∘L x ∘L J) e he heG hxe).eq ξ
    -- the bounded operator `x Ω ↦ x (j T ω)`
    let q : M.toStarSubalgebra →ₗ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype.toLinearMap
    let e : M.toStarSubalgebra →ₗ[ℂ] H := (ContinuousLinearMap.apply ℂ H (j ω)).toLinearMap ∘ₗ q
    let f : M.toStarSubalgebra →ₗ[ℂ] H :=
      (ContinuousLinearMap.apply ℂ H (j (T ω))).toLinearMap ∘ₗ q
    have hdense : DenseRange e := by
      refine hΩ.mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hbound : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖e x‖ := by
      refine ⟨‖T‖, fun x ↦ norm_apply_le (y := x.1 ∘L J) ?_ ω⟩
      ext ξ
      have := hcomp (star x.1 * x.1) (mul_mem (star_mem x.2) x.2) ξ
      simpa [adjoint_comp, star_eq_adjoint, J] using this
    let b : H →L[ℂ] H := f.extendOfNorm e
    have hb : ∀ x ∈ M, b (x (j ω)) = x (j (T ω)) := fun x hx ↦
      LinearMap.extendOfNorm_eq hdense hbound ⟨x, hx⟩
    have hext {c d : H →L[ℂ] H} (hcd : ∀ x ∈ M, c (x (j ω)) = d (x (j ω))) : c = d := by
      refine ContinuousLinearMap.ext fun ξ ↦
        congrFun (c.continuous.ext_on hΩ d.continuous ?_) ξ
      rintro _ ⟨x, hx, rfl⟩
      exact hcd x hx
    refine ⟨b, VonNeumannAlgebra.mem_commutant_iff.2 fun y hy ↦ hext fun x hx ↦ ?_,
      fun u hu ↦ hext fun x hx ↦ ?_, fun ξ ↦ ?_⟩
    · have := hb _ (mul_mem hy hx)
      simp only [mul_apply_eq_comp] at this ⊢
      rw [this, hb x hx]
    · have hconj (ξ : K) : (u : H →L[ℂ] H) (x (j ξ)) =
          ((u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) (j ξ) := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp,
          LinearIsometry.star_unitary_apply_of_range_eq hj hu]
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hconj, hb _ (hG u hu x hx), hb x hx, hconj]
    · have hP : b ∘L J ∘L adjoint J = J ∘L T ∘L adjoint J := hext fun x hx ↦ by
        obtain ⟨a, ha, -, hxa⟩ := LinearIsometry.exists_mem_commute_apply_adjoint_apply hG hj hx
        change b (j (adjoint J (x (j ω)))) = j (T (adjoint J (x (j ω))))
        rw [hxa, hb a ha, ← hxa, hcomp x hx]
      have := DFunLike.congr_fun hP (j ξ)
      simpa [J, LinearIsometry.adjoint_apply_apply] using this.symm
  · ext ξ
    refine j.injective ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hSa, hTb, hTb, hSa, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp,
      VonNeumannAlgebra.mem_commutant_iff.1 hb a ha]

end CftAnyons
