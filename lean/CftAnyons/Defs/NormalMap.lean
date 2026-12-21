/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # Maps continuous on norm balls for the strong operator topologies -/

@[expose] public section

open Set Filter Topology

namespace CftAnyons

variable {H K E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A map `π : B(H) → B(K)` is normal on a set `M` of operators (in use, a von Neumann algebra): on
each norm-bounded part of `M` it is continuous from the strong operator topology to the strong
operator topology, i.e. for the topologies of pointwise convergence (`H →Lₚₜ[ℂ] H`).
`db: normal-map` -/
def IsNormalOn (M : Set (H →L[ℂ] H)) (π : (H →L[ℂ] H) → (K →L[ℂ] K)) : Prop :=
  ∀ r : ℝ,
    ContinuousOn
      (fun X : H →Lₚₜ[ℂ] H ↦ (show K →Lₚₜ[ℂ] K from π (show H →L[ℂ] H from X)))
      {X : H →Lₚₜ[ℂ] H | (show H →L[ℂ] H from X) ∈ M ∧ ‖(show H →L[ℂ] H from X)‖ ≤ r}

variable {M : Set (H →L[ℂ] H)} {π : (H →L[ℂ] H) → (K →L[ℂ] K)}

/-- A normal map takes pointwise convergence within one norm ball to pointwise convergence.
`db: normal-map` -/
theorem IsNormalOn.tendsto_apply (hπ : IsNormalOn M π)
    {α : Type*} {l : Filter α} {r : ℝ} {a : α → H →L[ℂ] H} {b : H →L[ℂ] H}
    (ha : ∀ᶠ i in l, a i ∈ M ∧ ‖a i‖ ≤ r) (hb : b ∈ M ∧ ‖b‖ ≤ r)
    (h : ∀ ξ : H, Tendsto (fun i ↦ a i ξ) l (𝓝 (b ξ))) (ξ : K) :
    Tendsto (fun i ↦ π (a i) ξ) l (𝓝 (π b ξ)) := by
  have hStrong : Tendsto (fun i ↦ (show H →Lₚₜ[ℂ] H from a i)) l
      (𝓝 (show H →Lₚₜ[ℂ] H from b)) :=
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr h
  have hImage := (hπ r _ hb).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hStrong, ha⟩)
  exact PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hImage ξ

/-- Normality on a set implies normality on each subset. `db: normal-map` -/
theorem IsNormalOn.mono {N : Set (H →L[ℂ] H)} (hπ : IsNormalOn N π) (hMN : M ⊆ N) :
    IsNormalOn M π :=
  fun r ↦ (hπ r).mono fun _ h ↦ ⟨hMN h.1, h.2⟩

/-- The identity map is normal on every set of operators. `db: normal-map` -/
theorem IsNormalOn.id (M : Set (H →L[ℂ] H)) : IsNormalOn M id :=
  fun _ ↦ continuous_id.continuousOn

/-- Normal maps compose when the inner map sends each norm ball in its domain into some
norm ball in the domain of the outer map. `db: normal-map` -/
theorem IsNormalOn.comp {N : Set (K →L[ℂ] K)} {σ : (K →L[ℂ] K) → (E →L[ℂ] E)}
    (hσ : IsNormalOn N σ) (hπ : IsNormalOn M π)
    (hball : ∀ r : ℝ, ∃ s : ℝ, ∀ X ∈ M, ‖X‖ ≤ r → π X ∈ N ∧ ‖π X‖ ≤ s) :
    IsNormalOn M (σ ∘ π) := by
  intro r
  obtain ⟨s, hs⟩ := hball r
  exact (hσ s).comp (hπ r) fun X hX ↦ hs X hX.1 hX.2

/-- Applying fixed bounded operators on either side preserves normality. `db: normal-map` -/
theorem IsNormalOn.comp_clm (hπ : IsNormalOn M π)
    (T : K →L[ℂ] E) (T' : E →L[ℂ] K) :
    IsNormalOn M (fun X ↦ T ∘L π X ∘L T') := by
  intro r
  exact ((PointwiseConvergenceCLM.postcomp E T).continuous.comp
    (PointwiseConvergenceCLM.precomp K T').continuous).comp_continuousOn (hπ r)

/-- Multiplication by fixed bounded operators on either side preserves normality.
`db: normal-map` -/
theorem IsNormalOn.mul (hπ : IsNormalOn M π) (T T' : K →L[ℂ] K) :
    IsNormalOn M (fun X ↦ T * π X * T') :=
  hπ.comp_clm T T'

/-- For normality on a norm ball, each target vector and tolerance can be tested using
finitely many source vectors and a common tolerance. `db: normal-map` -/
theorem isNormalOn_iff_finite_tests :
    IsNormalOn M π ↔
      ∀ (r : ℝ), ∀ X ∈ M, ‖X‖ ≤ r → ∀ (ξ : K) (ε : ℝ), 0 < ε →
        ∃ (s : Set H) (δ : ℝ), s.Finite ∧ 0 < δ ∧
          ∀ Y ∈ M, ‖Y‖ ≤ r → (∀ η ∈ s, ‖Y η - X η‖ < δ) → ‖π Y ξ - π X ξ‖ < ε := by
  constructor
  · intro hπ r X hX hXr ξ ε hε
    let x : H →Lₚₜ[ℂ] H := X
    let B : Set (H →Lₚₜ[ℂ] H) := {Y | (show H →L[ℂ] H from Y) ∈ M ∧
      ‖(show H →L[ℂ] H from Y)‖ ≤ r}
    have hlim := hπ.tendsto_apply (a := fun Y : H →Lₚₜ[ℂ] H ↦ show H →L[ℂ] H from Y)
      (l := 𝓝[B] x) self_mem_nhdsWithin ⟨hX, hXr⟩
      (fun η ↦ (continuous_eval_const η).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ξ
    have hsmall : ∀ᶠ Y : H →Lₚₜ[ℂ] H in 𝓝[B] x,
        ‖π (show H →L[ℂ] H from Y) ξ - π X ξ‖ < ε := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hlim ε hε
    have hbasis := (PointwiseConvergenceCLM.hasBasis_nhds_zero_of_basis
      (Metric.nhds_basis_ball (x := (0 : H)))).nhds_of_zero x
    obtain ⟨⟨s, δ⟩, ⟨hs, hδ⟩, htest⟩ :=
      hbasis.mem_iff.mp (eventually_nhdsWithin_iff.mp hsmall)
    refine ⟨s, δ, hs, hδ, fun Y hY hYr h ↦ htest ?_ ⟨hY, hYr⟩⟩
    intro η hη
    change dist (Y η - X η) (0 : H) < δ
    simpa [dist_eq_norm] using h η hη
  · intro h r X hX
    apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
    intro ξ
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨s, δ, hs, hδ, htest⟩ :=
      h r (show H →L[ℂ] H from X) hX.1 hX.2 ξ ε hε
    have hsmall : ∀ᶠ Y in 𝓝[{Y : H →Lₚₜ[ℂ] H |
        (show H →L[ℂ] H from Y) ∈ M ∧ ‖(show H →L[ℂ] H from Y)‖ ≤ r}] X,
        ∀ η ∈ s, ‖Y η - X η‖ < δ := by
      apply hs.eventually_all.mpr
      intro η _
      have hc : Continuous (fun Y : H →Lₚₜ[ℂ] H ↦ Y η) := continuous_eval_const η
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) δ hδ
    filter_upwards [hsmall, self_mem_nhdsWithin] with Y hY hYr
    rw [dist_eq_norm]
    exact htest Y hYr.1 hYr.2 hY

end CftAnyons
