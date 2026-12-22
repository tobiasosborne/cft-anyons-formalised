/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocallyNormalFamily
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # Spatial representations of the arc algebras of a circle net

The hypothesis on a net that stands for the uniqueness of normal representations of type III
factors on separable spaces. It speaks of representations on the space of the net only, so it has
no condition on the size of another space. -/

@[expose] public section

open Set OnePoint Topology

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Every locally normal representation of the algebra of one arc on the space of the net is
unitarily equivalent to the identity representation.
`db: circle-net-spatial-arc-representations` -/
def CircleNet.HasSpatialArcRepresentations (A : CircleNet H) : Prop :=
  ∀ (I : ProperArc) (π : (H →L[ℂ] H) → (H →L[ℂ] H)), A.IsLocallyNormalRep {I} π →
    ∃ V ∈ unitary (H →L[ℂ] H), ∀ a ∈ A.algebras I, π a = V * a * star V

/-- The trivial net has spatial arc representations.
`db: circle-net-spatial-arc-representations` -/
theorem trivialCircleNet_hasSpatialArcRepresentations :
    trivialCircleNet.HasSpatialArcRepresentations := by
  intro I π hπ
  refine ⟨1, one_mem _, fun a ha ↦ ?_⟩
  have hs : a = (a 1) • (1 : ℂ →L[ℂ] ℂ) := by ext; simp
  rw [one_mul, star_one, mul_one, hs, hπ.map_smul I rfl _ _ (one_mem _), hπ.map_one]

/-- The derived rule on any space that is isometric to the space of the net.
`db: circle-net-spatial-arc-representations` -/
theorem CircleNet.HasSpatialArcRepresentations.exists_equiv {A : CircleNet H}
    (hA : A.HasSpatialArcRepresentations) (e : H ≃ₗᵢ[ℂ] K) (I : ProperArc)
    {π : (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalRep {I} π) :
    ∃ V : H ≃ₗᵢ[ℂ] K, ∀ a ∈ A.algebras I,
      π a = (V : H →L[ℂ] K) ∘L a ∘L (V.symm : K →L[ℂ] H) := by
  obtain ⟨u, hu, hq⟩ := hA I _ (hπ.starAlgHom_comp (StarAlgHom.ofClass e.symm.conjStarAlgEquiv)
    ((IsNormalOn.id univ).comp_clm (e.symm : K →L[ℂ] H) (e : H →L[ℂ] K)))
  let U := Unitary.linearIsometryEquiv ⟨u, hu⟩
  have hU (x : H) : U.symm x = star u x := rfl
  have hU' (x : H) : U x = u x := rfl
  refine ⟨U.trans e, fun a ha ↦ ?_⟩
  have h : e.symm.conjStarAlgEquiv (π a) = u * a * star u := hq a ha
  ext x
  have hx := congrArg (fun T : H →L[ℂ] H ↦ e (T (e.symm x))) h
  simpa [hU, hU'] using hx

/-- A net with a vector `e` that is an eigenvector of one arc algebra, and with a nonzero operator
there that kills `e`, does not have spatial arc representations: the character of `e` gives a
representation by scalars, which is not faithful. The constant diagonal net on `ℂ²` is such. -/
example {A : CircleNet H} {I : ProperArc} {e : H} (he : ‖e‖ = 1)
    (hev : ∀ a ∈ A.algebras I, a e = inner ℂ e (a e) • e) {q : H →L[ℂ] H}
    (hq : q ∈ A.algebras I) (hqe : q e = 0) (hq0 : q ≠ 0) :
    ¬ A.HasSpatialArcRepresentations := by
  intro hA
  have hee : inner ℂ e e = (1 : ℂ) := by simp [inner_self_eq_norm_sq_to_K, he]
  let π (a : H →L[ℂ] H) : H →L[ℂ] H := (inner ℂ e (a e) : ℂ) • 1
  suffices hπ : A.IsLocallyNormalRep {I} π by
    obtain ⟨V, hV, h⟩ := hA I π hπ
    have h₀ : V * q * star V = 0 := by rw [← h q hq]; simp [π, hqe]
    refine hq0 ?_
    calc q = (star V * V) * q * (star V * V) := by
          rw [Unitary.star_mul_self_of_mem hV, one_mul, mul_one]
      _ = star V * (V * q * star V) * V := by simp only [mul_assoc]
      _ = 0 := by rw [h₀, mul_zero, zero_mul]
  refine ⟨by simp [π, he], ?_, ?_, ?_, ?_, ?_⟩ <;> rintro _ rfl
  · intro a _ b _; simp [π, inner_add_right, add_smul]
  · intro z a _; simp [π, inner_smul_right, smul_smul]
  · intro a ha b hb
    have hm : inner ℂ e ((a * b) e) = (inner ℂ e (a e) * inner ℂ e (b e) : ℂ) := by
      change inner ℂ e (a (b e)) = _
      conv_lhs => rw [hev b hb, _root_.map_smul, inner_smul_right]
      ring
    simp only [π, hm]
    ext v; simp [smul_smul, mul_comm]
  · intro a _
    have : (inner ℂ e (star a e) : ℂ) = star (inner ℂ e (a e)) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      simp
    simp only [π, this, star_smul, star_one]
  · intro s X hX
    apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
    intro v
    have hc : Continuous fun Y : H →Lₚₜ[ℂ] H ↦ (inner ℂ e (Y e) : ℂ) • v :=
      (continuous_const.inner (continuous_eval_const e)).smul continuous_const
    exact (hc.tendsto X).mono_left nhdsWithin_le_nhds

end CftAnyons
