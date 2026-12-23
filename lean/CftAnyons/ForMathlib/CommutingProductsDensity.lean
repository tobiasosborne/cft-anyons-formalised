/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import CftAnyons.ForMathlib.StrongDensity

/-!
# Products from two commuting von Neumann algebras

The span of the products `a * b` with factors in two commuting von Neumann algebras is strongly
dense in the von Neumann algebra that they generate. So a strongly continuous linear map that takes
these products into a von Neumann algebra takes the generated algebra into it.
-/

@[expose] public section

open Set
open scoped Pointwise Topology

namespace VonNeumannAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A von Neumann algebra is closed in the topology of pointwise convergence. -/
theorem isClosed_pointwise (Q : VonNeumannAlgebra H) :
    IsClosed {T : H →Lₚₜ[ℂ] H | (show H →L[ℂ] H from T) ∈ Q} := by
  have hQ (T : H →L[ℂ] H) : T ∈ Q ↔ ∀ C ∈ Q.commutant, ∀ ξ, C (T ξ) = T (C ξ) := by
    conv_lhs => rw [← Q.commutant_commutant, mem_commutant_iff]
    exact forall₂_congr fun C _ ↦ ContinuousLinearMap.ext_iff
  have h : {T : H →Lₚₜ[ℂ] H | (show H →L[ℂ] H from T) ∈ Q} =
      ⋂ C ∈ Q.commutant, ⋂ ξ : H, {T : H →Lₚₜ[ℂ] H | C (T ξ) = T (C ξ)} := by
    ext T
    refine (hQ T).trans ?_
    simp only [mem_iInter]
    rfl
  rw [h]
  exact isClosed_biInter fun C _ ↦ isClosed_iInter fun ξ ↦
    isClosed_eq (C.continuous.comp (continuous_eval_const ξ)) (continuous_eval_const (C ξ))

/-- The span of the products from two commuting von Neumann algebras, as a star subalgebra. -/
private noncomputable def productSpan (M₁ M₂ : VonNeumannAlgebra H)
    (hc : ∀ a ∈ M₁, ∀ b ∈ M₂, Commute a b) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := Submodule.span ℂ ((M₁ : Set (H →L[ℂ] H)) * (M₂ : Set (H →L[ℂ] H)))
  zero_mem' := zero_mem _
  add_mem' := add_mem
  mul_mem' {x y} hx hy := by
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨a', ha', b', hb', rfl⟩, rfl⟩
    refine ⟨a * a', mul_mem ha ha', b * b', mul_mem hb hb', ?_⟩
    change a * a' * (b * b') = a * b * (a' * b')
    rw [mul_assoc, ← mul_assoc a', (hc a' ha' b hb).eq, mul_assoc, mul_assoc]
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, one_mem M₁, 1, one_mem M₂, mul_one 1⟩)
  star_mem' {x} hx := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      refine Submodule.subset_span ⟨star a, star_mem ha, star b, star_mem hb, ?_⟩
      change star a * star b = star (a * b)
      rw [star_mul, (hc _ (star_mem ha) _ (star_mem hb)).eq]
    | zero => simp
    | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
    | smul z x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

/-- A strongly continuous linear map that takes the products `a * b` from two commuting von Neumann
algebras into a von Neumann algebra `Q` takes the von Neumann algebra that they generate
into `Q`. -/
theorem map_mem_of_forall_mul_mem {M₁ M₂ : VonNeumannAlgebra H}
    (hc : ∀ a ∈ M₁, ∀ b ∈ M₂, Commute a b) {Q : VonNeumannAlgebra K}
    {Φ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)}
    (hΦ : Continuous fun T : H →Lₚₜ[ℂ] H ↦
      (show K →Lₚₜ[ℂ] K from Φ (show H →L[ℂ] H from T)))
    (h : ∀ a ∈ M₁, ∀ b ∈ M₂, Φ (a * b) ∈ Q) {T : H →L[ℂ] H}
    (hT : T ∈ centralizer (centralizer (M₁ ∪ M₂ : Set (H →L[ℂ] H)))) : Φ T ∈ Q := by
  let R := productSpan M₁ M₂ hc
  have hR : (M₁ ∪ M₂ : Set (H →L[ℂ] H)) ⊆ R := by
    rintro a (ha | ha)
    · exact Submodule.subset_span ⟨a, ha, 1, one_mem M₂, mul_one a⟩
    · exact Submodule.subset_span ⟨1, one_mem M₁, a, ha, one_mul a⟩
  have hTR : T ∈ centralizer (centralizer (R : Set (H →L[ℂ] H))) :=
    centralizer_subset (centralizer_subset hR) hT
  -- `T` is a strong limit of members of the span
  have hcl : (show H →Lₚₜ[ℂ] H from T) ∈
      closure {X : H →Lₚₜ[ℂ] H | (show H →L[ℂ] H from X) ∈ R} := by
    have hbasis := (PointwiseConvergenceCLM.hasBasis_nhds_zero_of_basis (𝕜₁ := ℂ) (𝕜₂ := ℂ)
      (σ := RingHom.id ℂ) (E := H) (Metric.nhds_basis_ball (x := (0 : H)))).nhds_of_zero
      (show H →Lₚₜ[ℂ] H from T)
    refine (mem_closure_iff_nhds_basis hbasis).2 ?_
    rintro ⟨s, δ⟩ ⟨hs, hδ⟩
    have hs : s.Finite := hs
    let e := hs.toFinset.equivFin.symm
    obtain ⟨a, ha, hn⟩ := CftAnyons.StarSubalgebra.exists_forall_norm_sub_lt_of_mem_centralizer
      R T hTR (fun i ↦ (e i : H)) hδ
    refine ⟨a, ha, fun η hη ↦ ?_⟩
    have := hn (e.symm ⟨η, hs.mem_toFinset.2 hη⟩)
    rw [Equiv.apply_symm_apply, norm_sub_rev] at this
    change dist (a η - T η) (0 : H) < δ
    simpa [dist_eq_norm] using this
  have hmem := map_mem_closure (t := {X : K →Lₚₜ[ℂ] K | (show K →L[ℂ] K from X) ∈ Q}) hΦ hcl ?_
  · rwa [Q.isClosed_pointwise.closure_eq] at hmem
  intro X hX
  change Φ (show H →L[ℂ] H from X) ∈ Q
  refine (Submodule.span_le (p := Submodule.comap Φ Q.toSubalgebra.toSubmodule)).2 ?_ hX
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

end VonNeumannAlgebra
