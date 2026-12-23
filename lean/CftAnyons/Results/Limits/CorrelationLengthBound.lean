/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.LatticeCorrelation
public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.VacuumScalingLimit

/-!
# The correlation length of lattice states that converge to a vacuum

Let states of rings of sites converge to the vacuum of a net along bounded local representatives. If
the vacuum is cyclic for the algebra of one arc and the algebra of a second arc at a positive
distance is not scalar, then the correlation length of the states is, up to a logarithm, at least of
the order of the size of the ring. The ground states of every vacuum scaling limit converge in this
way, in particular those of the lattice models of L94.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

/-- States that converge to the vacuum of a net with bounded local representatives have no
correlation length much shorter than the ring: at most by the logarithm of its size.
`module: correlation-length-bound.length` -/
theorem HasVacuumRepresentatives.exists_forall_correlationLength_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {κ : Type*} {l : Filter κ}
    {𝔄 : κ → Type*} [∀ k, NormedRing (𝔄 k)] {loc : ∀ k, ProperArc → Set (𝔄 k)}
    {ω : ∀ k, 𝔄 k → ℂ} {A : CircleNet H} (hω : HasVacuumRepresentatives l loc ω A)
    {I J : ProperArc} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ < δ') (hIJ : I.IsSeparatedBy J δ')
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hJ : ∃ b ∈ A.algebras J, ∀ z : ℂ, b ≠ z • 1) (M : κ → ℕ) (C p : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ k in l, ∀ ξ : ℝ, 0 < ξ → HasCorrelationDecay (loc k) (ω k) (M k) C p ξ →
      δ * M k ≤ ξ * (c₀ + p * Real.log (1 + M k)) := by
  sorry

/-- On rings of growing size no length is a correlation length of all states.
`module: correlation-length-bound.unbounded` -/
theorem HasVacuumRepresentatives.not_hasCorrelationDecay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {κ : Type*} {l : Filter κ}
    {𝔄 : κ → Type*} [∀ k, NormedRing (𝔄 k)] {loc : ∀ k, ProperArc → Set (𝔄 k)}
    {ω : ∀ k, 𝔄 k → ℂ} {A : CircleNet H} (hω : HasVacuumRepresentatives l loc ω A)
    {I J : ProperArc} {δ : ℝ} (hδ : 0 < δ) (hIJ : I.IsSeparatedBy J δ)
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hJ : ∃ b ∈ A.algebras J, ∀ z : ℂ, b ≠ z • 1) {M : κ → ℕ} (hM : Tendsto M l atTop) (C p ξ : ℝ)
    (hξ : 0 < ξ) :
    ∀ᶠ k in l, ¬HasCorrelationDecay (loc k) (ω k) (M k) C p ξ := by
  sorry

/-- In a vacuum scaling limit, vectors of the rings that converge to the vacuum, up to phases, have
bounded local representatives. `module: correlation-length-bound.vectors` -/
theorem IsVacuumScalingLimit.hasVacuumRepresentatives
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hrep : L.Represents A) (ψ : ∀ k, K k)
    (θ : ℕ → ℂ) (hθ : ∀ k, ‖θ k‖ = 1)
    (hψ : Tendsto (fun k ↦ θ k • j k (ψ k)) atTop (𝓝 (J A.vacuum))) :
    HasVacuumRepresentatives atTop (fun k I ↦ (L.arc k I : Set (O.𝔄 k)))
      (fun k x ↦ ⟪ψ k, O.π k x (ψ k)⟫_ℂ) A := by
  sorry

/-- In particular the ground states of the Hamiltonians.
`module: correlation-length-bound.ground_states` -/
theorem IsVacuumScalingLimit.hasVacuumRepresentatives_ground
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hrep : L.Represents A)
    (hh : ∀ k, IsSelfAdjoint (h k)) (hdyn : NetDynamics A.vacuum Rot X)
    (hsurj : ∀ k, Function.Surjective (O.π k)) (ψ : ∀ k, K k) (E : ℕ → ℝ) (hψ : ∀ k, ‖ψ k‖ = 1)
    (hE : ∀ k, O.π k (h k) (ψ k) = (E k : ℂ) • ψ k) (hE' : ∀ k, (E k : ℂ) • 1 ≤ O.π k (h k)) :
    HasVacuumRepresentatives atTop (fun k I ↦ (L.arc k I : Set (O.𝔄 k)))
      (fun k x ↦ ⟪ψ k, O.π k x (ψ k)⟫_ℂ) A := by
  sorry

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing in
/-- The rings of L94: the ground states of the lattice model of a net have no correlation length
much shorter than the ring. `module: correlation-length-bound.rings` -/
theorem _root_.CategoryTheory.Center.LatticeVacuumModel.exists_forall_correlationLength_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
    [IsUnitaryFusionCategory C] {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} {T : FiniteSpinTower A Rot X}
    {W : LatticeSchedule Y T.n T.d T.c} (𝓛 : LatticeVacuumModel Y Y' T W)
    (hrep : 𝓛.loc.Represents A) (hsurj : ∀ k, Function.Surjective (𝓛.obs.π k)) {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ) (hdyn : NetDynamics A.vacuum Rot X)
    {I I' : ProperArc} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ < δ') (hI : I.IsSeparatedBy I' δ')
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hI' : ∃ b ∈ A.algebras I', ∀ z : ℂ, b ≠ z • 1)
    (ψ : ∀ k, NeutralRing C Y (W.size k)) (E : ℕ → ℝ) (hψ : ∀ k, ‖ψ k‖ = 1)
    (hE : ∀ k, stageProjection Y _ (𝓛.h k) (ψ k) = (E k : ℂ) • ψ k)
    (hE' : ∀ k, (E k : ℂ) • 1 ≤ stageProjection Y _ (𝓛.h k)) (c p : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ k in atTop, ∀ ξ : ℝ, 0 < ξ →
      HasCorrelationDecay (fun I ↦ (𝓛.loc.arc k I : Set (StageAlgebra C Y (W.size k))))
        (fun x ↦ ⟪ψ k, stageProjection Y _ x (ψ k)⟫_ℂ) (W.size k) c p ξ →
      δ * W.size k ≤ ξ * (c₀ + p * Real.log (1 + W.size k)) := by
  obtain ⟨c₀, h0, h⟩ := (Q.hasVacuumRepresentatives_ground hrep 𝓛.isSelfAdjoint hdyn hsurj ψ E hψ
    hE hE').exists_forall_correlationLength_ge hδ hδ' hI hcyc hI' W.size c p
  exact ⟨c₀, h0, h⟩

end CftAnyons
