/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.LatticeCorrelation
public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.UnitSite
import CftAnyons.Results.Fusion.LatticeVacuumLimit
import CftAnyons.Results.Fusion.UniformInverse
import CftAnyons.Results.Fusion.UniformInverseCompletelyRational
import CftAnyons.Results.Limits.CircuitDepthBound
import CftAnyons.Results.Limits.CorrelationLengthBound
import CftAnyons.Results.Nets.MajoranaCompletelyRational
import CftAnyons.Results.Nets.ReehSchlieder

/-!
# Lattice ground states of a chiral net

The bounds of `CftAnyons.Results.Limits.CorrelationLengthBound` and
`CftAnyons.Results.Limits.CircuitDepthBound` for Möbius covariant nets on a space of dimension other
than one. By the theorem of Reeh and Schlieder such a net satisfies their two hypotheses for all
arcs, so the arcs disappear from the statement: the bounds hold with every constant below one half,
the supremum of the distances of two arcs in turns.

* `CftAnyons.LocalMobiusNet.exists_forall_correlationLength_ge`: states of rings that converge to
  the vacuum have no correlation length much shorter than the ring.
* `CftAnyons.LocalMobiusNet.eventually_circuitDepth_ge`: they are not made by shallow circuits from
  states without correlations.
* `CategoryTheory.Center.exists_lattice_groundState_bounds`: lattice models for every completely
  rational net of this kind, on every unit site, whose ground states obey both bounds.
* `CftAnyons.exists_completelyRational_finrank_ne_one`: there is such a net.

This is not a proof of criticality. A cat state on a ring of spins, with all operators on the arcs
as local observables, obeys both bounds too. The decay that is excluded is one for operators on
whole arcs, the circuits are exact and their gates lie in the algebras of the arcs. Nothing is said
on the energy gap of a lattice Hamiltonian in units of its couplings.
-/

@[expose] public section

noncomputable section

universe v u w

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

/-- Two arcs can have any distance below one half. -/
private theorem exists_isSeparatedBy {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 2) :
    ∃ I J : ProperArc, I.IsSeparatedBy J r :=
  ⟨_, _, 0, 1 / 2 - r, 1 / 2, 1 - r, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, rfl, rfl⟩

namespace LocalMobiusNet

/-- States of rings that converge to the vacuum of a Möbius covariant net, on a space of dimension
other than one, have no correlation length much shorter than the ring.
`module: chiral-ground-states.length` -/
theorem exists_forall_correlationLength_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : LocalMobiusNet H) (hH : Module.finrank ℂ H ≠ 1)
    {κ : Type*} {l : Filter κ}
    {𝔄 : κ → Type*} [∀ k, NormedRing (𝔄 k)] {loc : ∀ k, ProperArc → Set (𝔄 k)}
    {ω : ∀ k, 𝔄 k → ℂ} (hω : HasVacuumRepresentatives l loc ω A.toCircleNet)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (M : κ → ℕ) (C p : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ k in l, ∀ ξ : ℝ, 0 < ξ → HasCorrelationDecay (loc k) (ω k) (M k) C p ξ →
      δ * M k ≤ ξ * (c₀ + p * Real.log (1 + M k)) := by
  obtain ⟨r, hr, hr'⟩ := exists_between hδ'
  obtain ⟨I, J, hIJ⟩ := exists_isSeparatedBy (hδ.trans hr) hr'
  exact hω.exists_forall_correlationLength_ge hδ hr hIJ (A.hasCyclicSeparatingVacuum I).1
    (A.exists_forall_ne_smul_one hH J) M C p

/-- States of rings that converge to the vacuum of a Möbius covariant net, on a space of dimension
other than one, are not made by shallow circuits from states without correlations.
`module: chiral-ground-states.depth` -/
theorem eventually_circuitDepth_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : LocalMobiusNet H) (hH : Module.finrank ℂ H ≠ 1)
    {κ : Type*} {l : Filter κ}
    {𝔄 : κ → Type*} [∀ k, NormedRing (𝔄 k)] [∀ k, StarRing (𝔄 k)] [∀ k, Algebra ℂ (𝔄 k)]
    [∀ k, StarModule ℂ (𝔄 k)] {loc : ∀ k, ProperArc → StarSubalgebra ℂ (𝔄 k)}
    (hmono : ∀ k, Monotone (loc k))
    (hcomm : ∀ k ⦃I J : ProperArc⦄, Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
      ∀ x ∈ loc k I, ∀ y ∈ loc k J, Commute x y)
    {ω : ∀ k, 𝔄 k → ℂ}
    (hω : HasVacuumRepresentatives l (fun k I ↦ (loc k I : Set (𝔄 k))) ω A.toCircleNet)
    {δ : ℝ} (hδ : δ < 1 / 2) (M : κ → ℕ) :
    ∀ᶠ k in l, ∀ (D : ℕ) (ρ : ℝ) (W : 𝔄 k) (ϖ : 𝔄 k → ℂ), 0 ≤ ρ →
      IsArcCircuit (fun I ↦ (loc k I : Set (𝔄 k))) D (ρ / M k) W →
      IsArcProductState (fun I ↦ (loc k I : Set (𝔄 k))) ϖ → (∀ x, ω k x = ϖ (star W * x * W)) →
      δ * M k ≤ 2 * ρ * D := by
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt hδ (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨I, J, hIJ⟩ := exists_isSeparatedBy ((le_max_right _ _).trans_lt hr) hr'
  exact hω.eventually_circuitDepth_ge hmono hcomm ((le_max_left _ _).trans_lt hr) hIJ
    (A.hasCyclicSeparatingVacuum I).1 (A.exists_forall_ne_smul_one hH J) M

end LocalMobiusNet

/-- There is a completely rational Möbius covariant net on a space of dimension other than one.
`module: chiral-ground-states.example` -/
theorem exists_completelyRational_finrank_ne_one :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : LocalMobiusNet H) (X : H →L[ℂ] H),
      IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X ∧
        Module.finrank ℂ H ≠ 1 := by
  obtain ⟨H, _, _, _, A, X, hA, -, -, -, h⟩ := exists_chiral_example
  refine ⟨H, _, _, _, A, X, hA, fun hH ↦ ?_⟩
  obtain ⟨I, J, -⟩ := exists_isSeparatedBy (r := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨a, -, b, -, hab⟩ := h I
  -- operators on a line commute
  have key (c : H →L[ℂ] H) : ∃ z : ℂ, c = z • 1 := by
    obtain ⟨z, hz, -⟩ := (c : H →ₗ[ℂ] H).existsUnique_eq_smul_id_of_finrank_eq_one hH
    exact ⟨z, ContinuousLinearMap.ext fun ξ ↦ LinearMap.congr_fun hz ξ⟩
  obtain ⟨z, rfl⟩ := key a
  exact hab ((Commute.one_left b).smul_left z)

end CftAnyons

namespace CategoryTheory.Center

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

/-- **Lattice models of a chiral net whose ground states have no fixed correlation length and are
not made by shallow circuits.** For every unit site of a unitary fusion category there is one dual
such that every completely rational Möbius covariant net on a space of dimension other than one has
a lattice model on the rings of the site whose vacuum scaling limit is the net, and whose ground
states obey both bounds: a decay of correlations on the ring of `M` sites with fixed constants needs
a length of at least the order of `M / log M`, and exact circuits of gates on `ρ` sites need a depth
of at least the order of `M / ρ`.

This is not a proof of criticality, and nothing is said on the energy gap of the lattice
Hamiltonians in units of their couplings. `module: chiral-ground-states.lattice` -/
theorem exists_lattice_groundState_bounds
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H) (X : H →L[ℂ] H),
        IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X →
        Module.finrank ℂ H ≠ 1 →
        ∃ (T : FiniteSpinTower A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X)
          (W : LatticeSchedule u.unitaryObj.obj.1 T.n T.d T.c)
          (𝓛 : LatticeVacuumModel u.unitaryObj.obj.1 D'.obj.1 T W)
          (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
          (j : ∀ k, NeutralRing C u.unitaryObj.obj.1 (W.size k) →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
          (σ : ∀ k, StageAlgebra C u.unitaryObj.obj.1 (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)),
          StrictMono W.size ∧ IsVacuumScalingLimit 𝓛.loc 𝓛.h A.toCircleNet X j J σ ∧
          ∀ (ψ : ∀ k, NeutralRing C u.unitaryObj.obj.1 (W.size k)) (E : ℕ → ℝ), (∀ k, ‖ψ k‖ = 1) →
            (∀ k, stageProjection u.unitaryObj.obj.1 _ (𝓛.h k) (ψ k) = (E k : ℂ) • ψ k) →
            (∀ k, (E k : ℂ) • 1 ≤ stageProjection u.unitaryObj.obj.1 _ (𝓛.h k)) →
            (∀ δ c p : ℝ, 0 < δ → δ < 1 / 2 → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ k in atTop, ∀ ξ : ℝ, 0 < ξ →
              HasCorrelationDecay
                (fun I ↦ (𝓛.loc.arc k I : Set (StageAlgebra C u.unitaryObj.obj.1 (W.size k))))
                (fun x ↦ ⟪ψ k, stageProjection u.unitaryObj.obj.1 _ x (ψ k)⟫_ℂ) (W.size k) c p ξ →
              δ * W.size k ≤ ξ * (c₀ + p * Real.log (1 + W.size k))) ∧
            ∀ δ : ℝ, δ < 1 / 2 → ∀ᶠ k in atTop, ∀ (D : ℕ) (ρ : ℝ)
              (V : StageAlgebra C u.unitaryObj.obj.1 (W.size k))
              (ϖ : StageAlgebra C u.unitaryObj.obj.1 (W.size k) → ℂ), 0 ≤ ρ →
              IsArcCircuit
                (fun I ↦ (𝓛.loc.arc k I : Set (StageAlgebra C u.unitaryObj.obj.1 (W.size k)))) D
                (ρ / W.size k) V →
              IsArcProductState
                (fun I ↦ (𝓛.loc.arc k I : Set (StageAlgebra C u.unitaryObj.obj.1 (W.size k)))) ϖ →
              (∀ x, ⟪ψ k, stageProjection u.unitaryObj.obj.1 _ x (ψ k)⟫_ℂ =
                ϖ (star V * x * V)) →
              δ * W.size k ≤ 2 * ρ * D := by
  have h₀ := uniformInverse.{v, u, w} u
  obtain ⟨D', P, hP, hD, h⟩ := h₀
  refine ⟨D', P, hP, hD, ?_⟩
  intro H _ _ _ A X hA hH
  have h₁ := h hA.isRationalVacuumNet
  obtain ⟨T, W, 𝓛, G, _, _, _, j, J, σ, hn, -, hrep, hsurj, Q, -⟩ := h₁
  refine ⟨T, W, 𝓛, G, ‹_›, ‹_›, ‹_›, j, J, σ, (W.sizes hn T.n_succ).1, Q, ?_⟩
  intro ψ E hψ hE hE'
  have hω := Q.hasVacuumRepresentatives_ground hrep 𝓛.isSelfAdjoint hA.dynamics hsurj ψ E hψ hE hE'
  refine ⟨fun δ c p hδ hδ' ↦ ?_, fun δ hδ ↦ ?_⟩
  · obtain ⟨c₀, h0, h⟩ := A.exists_forall_correlationLength_ge hH hω hδ hδ' W.size c p
    exact ⟨c₀, h0, h⟩
  · exact A.eventually_circuitDepth_ge hH 𝓛.loc.arc_mono 𝓛.loc.commute hω hδ W.size

end CategoryTheory.Center
