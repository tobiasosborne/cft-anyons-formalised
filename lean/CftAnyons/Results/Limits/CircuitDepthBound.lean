/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.CorrelationLengthBound

/-!
# The depth of circuits for lattice states that converge to a vacuum

Under the hypotheses of `CftAnyons.Results.Limits.CorrelationLengthBound`, states that are made by
circuits from states without correlations between disjoint arcs need a depth of the order of the
size of the ring.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

/-- One layer of a circuit moves an operator by at most the length of a gate on each side. -/
private theorem star_layer_mul_mul_mem {𝔄 : Type*} [NormedRing 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {loc : ProperArc → StarSubalgebra ℂ 𝔄} (hmono : Monotone loc)
    (hcomm : ∀ ⦃I J : ProperArc⦄, Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
      ∀ x ∈ loc I, ∀ y ∈ loc J, Commute x y) {w : ℝ} {E : List (ProperArc × 𝔄)}
    (hE : E.Pairwise fun g g' ↦ Disjoint (g.1 : Set (OnePoint ℝ)) g'.1)
    (hg : ∀ g ∈ E, g.2 ∈ unitary 𝔄 ∧ g.2 ∈ loc g.1 ∧
      ∃ (a b : ℝ) (hab : a < b) (hb : b < a + 1), b - a ≤ w ∧ g.1 = ProperArc.ofTurnIoo a b hab hb)
    {a b : ℝ} (hab : a < b) (hb : b < a + 1) (hw : 0 ≤ w) (hb' : b + w < a - w + 1) {x : 𝔄}
    (hx : x ∈ loc (ProperArc.ofTurnIoo a b hab hb)) :
    star (E.map Prod.snd).prod * x * (E.map Prod.snd).prod ∈
      loc (ProperArc.ofTurnIoo (a - w) (b + w) (by linarith) hb') := by
  set L := ProperArc.ofTurnIoo (a - w) (b + w) (by linarith) hb'
  -- the gates that miss the arc of `x` can be moved to the left and cancel
  have key : ∃ u v : 𝔄, (E.map Prod.snd).prod = u * v ∧ star u * u = 1 ∧ Commute u x ∧
      (∀ z, (∀ g ∈ E, Commute g.2 z) → Commute u z) ∧ v ∈ loc L := by
    clear_value L
    induction E with
    | nil => exact ⟨1, 1, by simp, by simp, Commute.one_left x, fun z _ ↦ Commute.one_left z,
        one_mem _⟩
    | cons g E ih => sorry
  sorry

/-- The light cone of a circuit: every layer moves an operator by at most the length of a gate on
each side. `module: circuit-depth-bound.light_cone` -/
theorem IsArcCircuit.star_mul_mul_mem {𝔄 : Type*} [NormedRing 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {loc : ProperArc → StarSubalgebra ℂ 𝔄} (hmono : Monotone loc)
    (hcomm : ∀ ⦃I J : ProperArc⦄, Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
      ∀ x ∈ loc I, ∀ y ∈ loc J, Commute x y)
    {D : ℕ} {w : ℝ} {W : 𝔄} (hW : IsArcCircuit (fun I ↦ (loc I : Set 𝔄)) D w W) (hw : 0 ≤ w)
    {a b : ℝ} (hab : a < b) (hb : b < a + 1) (hab' : a - D * w < b + D * w)
    (hb' : b + D * w < a - D * w + 1) {x : 𝔄} (hx : x ∈ loc (ProperArc.ofTurnIoo a b hab hb)) :
    star W * x * W ∈ loc (ProperArc.ofTurnIoo (a - D * w) (b + D * w) hab' hb') := by
  sorry

/-- States that converge to the vacuum of a net with bounded local representatives and are made from
states without correlations by circuits need a depth of the order of the size of the ring.
`module: circuit-depth-bound.depth` -/
theorem HasVacuumRepresentatives.eventually_circuitDepth_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {κ : Type*} {l : Filter κ}
    {𝔄 : κ → Type*} [∀ k, NormedRing (𝔄 k)] [∀ k, StarRing (𝔄 k)] [∀ k, Algebra ℂ (𝔄 k)]
    [∀ k, StarModule ℂ (𝔄 k)] {loc : ∀ k, ProperArc → StarSubalgebra ℂ (𝔄 k)}
    (hmono : ∀ k, Monotone (loc k))
    (hcomm : ∀ k ⦃I J : ProperArc⦄, Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
      ∀ x ∈ loc k I, ∀ y ∈ loc k J, Commute x y)
    {ω : ∀ k, 𝔄 k → ℂ} {A : CircleNet H}
    (hω : HasVacuumRepresentatives l (fun k I ↦ (loc k I : Set (𝔄 k))) ω A)
    {I J : ProperArc} {δ δ' : ℝ} (hδ' : δ < δ') (hIJ : I.IsSeparatedBy J δ')
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hJ : ∃ b ∈ A.algebras J, ∀ z : ℂ, b ≠ z • 1) (M : κ → ℕ) :
    ∀ᶠ k in l, ∀ (D : ℕ) (ρ : ℝ) (W : 𝔄 k) (ϖ : 𝔄 k → ℂ), 0 ≤ ρ →
      IsArcCircuit (fun I ↦ (loc k I : Set (𝔄 k))) D (ρ / M k) W →
      IsArcProductState (fun I ↦ (loc k I : Set (𝔄 k))) ϖ → (∀ x, ω k x = ϖ (star W * x * W)) →
      δ * M k ≤ 2 * ρ * D := by
  sorry

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing in
/-- The rings of L94: the ground states of the lattice model of a net are not made by circuits of
bounded depth. `module: circuit-depth-bound.rings` -/
theorem _root_.CategoryTheory.Center.LatticeVacuumModel.circuitDepth_ge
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
    {I I' : ProperArc} {δ δ' : ℝ} (hδ' : δ < δ') (hI : I.IsSeparatedBy I' δ')
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hI' : ∃ b ∈ A.algebras I', ∀ z : ℂ, b ≠ z • 1)
    (ψ : ∀ k, NeutralRing C Y (W.size k)) (E : ℕ → ℝ) (hψ : ∀ k, ‖ψ k‖ = 1)
    (hE : ∀ k, stageProjection Y _ (𝓛.h k) (ψ k) = (E k : ℂ) • ψ k)
    (hE' : ∀ k, (E k : ℂ) • 1 ≤ stageProjection Y _ (𝓛.h k)) :
    ∀ᶠ k in atTop, ∀ (D : ℕ) (ρ : ℝ) (V : StageAlgebra C Y (W.size k))
      (ϖ : StageAlgebra C Y (W.size k) → ℂ), 0 ≤ ρ →
      IsArcCircuit (fun I ↦ (𝓛.loc.arc k I : Set (StageAlgebra C Y (W.size k)))) D
        (ρ / W.size k) V →
      IsArcProductState (fun I ↦ (𝓛.loc.arc k I : Set (StageAlgebra C Y (W.size k)))) ϖ →
      (∀ x, ⟪ψ k, stageProjection Y _ x (ψ k)⟫_ℂ = ϖ (star V * x * V)) →
      δ * W.size k ≤ 2 * ρ * D :=
  (Q.hasVacuumRepresentatives_ground hrep 𝓛.isSelfAdjoint hdyn hsurj ψ E hψ
    hE hE').eventually_circuitDepth_ge 𝓛.loc.arc_mono 𝓛.loc.commute hδ' hI hcyc hI' W.size

end CftAnyons
