/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.TimeResolutionFamily
public import CftAnyons.Defs.TimeTranslate

/-!
# The clauses of the common vacuum theorem

The clauses of L94 §1 for one net and one site, collected in one property. It is the conclusion of
`IsLatticeRealised.clauses`, so every lattice realised net has it.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter MeasureTheory Topology
open NormedSpace (exp)
open scoped InnerProductSpace

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The clauses of L94 §1 for a net `A` with rotations `Rot` and heat `X` and a site `Y` with dual
`Y'`. One lattice model on the rings of `Y` and one limit space satisfy all of them: (1) growing
rings and terms of logarithmic range, (2) both heats and the interval algebras, (3) both real-time
evolutions, (4) products of reducing representatives, (5) products of lattice representatives in
slightly larger arcs, (6) products of time averages, (7) the vacuum as limit of the ground states,
with a uniform gap, (8) the rotations. Not among them are heats at inverse temperature `1 / n`,
Gibbs correlations and sectors at punctures. `db: lattice-clauses` -/
def HasLatticeClauses (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (A : CircleNet H)
    (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H) : Prop :=
  ∃ (T : FiniteSpinTower A Rot X) (W : LatticeSchedule Y T.n T.d T.c)
    (𝓛 : LatticeVacuumModel Y Y' T W)
    (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
    (σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)),
    -- (1) the rings grow and the range of the terms is logarithmic
    (StrictMono W.size ∧
      (∀ k, ((2 * W.m k : ℕ) : ℝ) ≤ 2 * W.logBound * (1 + Real.log (W.size k))) ∧
      Tendsto (fun k ↦ ((2 * W.m k : ℕ) : ℝ) / W.size k) atTop (𝓝 0)) ∧
    -- (2) both heats and the interval algebras
    IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ ∧
    -- (3) both real-time evolutions, locally uniformly in time
    (∀ (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ S →
      ‖j k (exp (((t : ℂ) * Complex.I) • stageProjection Y _ (𝓛.h k))
        (adjoint (j k).toContinuousLinearMap (J ξ))) - J (stripUnitary X t ξ)‖ < ε ∧
      ‖σ k (exp (((t : ℂ) * Complex.I) • 𝓛.h k)) (J ξ) - J (stripUnitary X t ξ)‖ < ε) ∧
    -- (4) products of the reducing representatives, with adjoints: every net operator has one in
    -- `M(I)`
    (∀ (I : ProperArc), ∀ a ∈ A.algebras I, ∃ Z ∈ 𝓛.loc.eventualSupport σ I,
      Commute Z (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap) ∧
        adjoint J.toContinuousLinearMap ∘L Z ∘L J.toContinuousLinearMap = a) ∧
    (∀ (m : ℕ) (Z : Fin m → G →L[ℂ] G),
      (∀ i, Commute (Z i) (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap)) →
        ∀ (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ S) →
          let R : ℝ → G →L[ℂ] G := fun s ↦ (j k).toContinuousLinearMap ∘L
            exp (((s : ℂ) * Complex.I) • stageProjection Y _ (𝓛.h k)) ∘L
              adjoint (j k).toContinuousLinearMap
          let y : G →L[ℂ] G := (List.ofFn fun i ↦
            σ k (exp (((t i : ℂ) * Complex.I) • 𝓛.h k)) * Z i *
            σ k (exp (((-t i : ℂ) * Complex.I) • 𝓛.h k))).prod
          let z : G →L[ℂ] G := (List.ofFn fun i ↦ R (t i) * Z i * R (-t i)).prod
          let b : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i)
            (adjoint J.toContinuousLinearMap ∘L Z i ∘L J.toContinuousLinearMap)).prod
          (‖y (J ξ) - J (b ξ)‖ < ε ∧ ‖adjoint y (J ξ) - J (adjoint b ξ)‖ < ε) ∧
            ‖z (J ξ) - J (b ξ)‖ < ε ∧ ‖adjoint z (J ξ) - J (adjoint b ξ)‖ < ε) ∧
    -- (5) every net operator has lattice representatives in each slightly larger arc, with the
    -- same products
    (∀ I I' : ProperArc, I.CompactlyInside I' → ∀ a ∈ A.algebras I,
      ∃ (x : ∀ k, StageAlgebra C Y (W.size k)) (M : ℝ), (∀ᶠ k in atTop, x k ∈ 𝓛.loc.arc k I') ∧
        (∀ k, ‖x k‖ ≤ M) ∧
        (∀ ξ, Tendsto (fun k ↦ σ k (x k) (J ξ)) atTop (𝓝 (J (a ξ)))) ∧
        ∀ ξ, Tendsto (fun k ↦ σ k (star (x k)) (J ξ)) atTop (𝓝 (J (adjoint a ξ)))) ∧
    (∀ (m : ℕ) (x : Fin m → ∀ k, StageAlgebra C Y (W.size k)) (M : ℝ) (a : Fin m → H →L[ℂ] H),
      (∀ i k, ‖x i k‖ ≤ M) →
      (∀ i ξ, Tendsto (fun k ↦ σ k (x i k) (J ξ)) atTop (𝓝 (J (a i ξ)))) →
      (∀ i ξ, Tendsto (fun k ↦ σ k (star (x i k)) (J ξ)) atTop (𝓝 (J (adjoint (a i) ξ)))) →
        ∀ (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ S) →
          let y : StageAlgebra C Y (W.size k) := (List.ofFn fun i ↦
            exp (((t i : ℂ) * Complex.I) • 𝓛.h k) * x i k *
              exp (((-t i : ℂ) * Complex.I) • 𝓛.h k)).prod
          let b : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i) (a i)).prod
          (‖σ k y (J ξ) - J (b ξ)‖ < ε ∧ ‖σ k (star y) (J ξ) - J (adjoint b ξ)‖ < ε) ∧
            ‖j k (stageProjection Y _ y (adjoint (j k).toContinuousLinearMap (J ξ))) -
              J (b ξ)‖ < ε ∧
            ‖j k (stageProjection Y _ (star y) (adjoint (j k).toContinuousLinearMap (J ξ))) -
              J (adjoint b ξ)‖ < ε) ∧
    -- (6) one width `1/n` for all observables: the averaged evolutions converge to the physical
    -- projection, and products of averages of arbitrary bounded observables converge, with
    -- adjoints
    (∀ f : ℝ → ℂ, Integrable f → ∫ s, f s = 1 →
      IsTimeResolution (fun k ↦ stageProjection Y _ (𝓛.h k)) j J f (fun k ↦ (T.n k : ℝ)⁻¹) ∧
      (∀ g ∈ ({f, fun t ↦ starRingEnd ℂ (f t)} : Set (ℝ → ℂ)), ∀ ζ : G,
        Tendsto (fun k ↦ σ k (∫ t : ℝ, ((((T.n k : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * g (t / (T.n k : ℝ)⁻¹)) •
          exp (((t : ℂ) * Complex.I) • 𝓛.h k)) ζ) atTop
            (𝓝 (J (adjoint J.toContinuousLinearMap ζ)))) ∧
      ∀ (m : ℕ) (x : Fin m → ∀ k, StageAlgebra C Y (W.size k)) (M : ℝ) (a : Fin m → G →L[ℂ] G),
        (∀ i k, ‖x i k‖ ≤ M) →
        (∀ i ξ, Tendsto (fun k ↦ σ k (x i k) (J ξ)) atTop (𝓝 (a i (J ξ)))) →
        (∀ i ξ, Tendsto (fun k ↦ σ k (star (x i k)) (J ξ)) atTop (𝓝 (adjoint (a i) (J ξ)))) →
        ∀ (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ S) →
          let y : StageAlgebra C Y (W.size k) := (List.ofFn fun i ↦ ∫ s : ℝ,
            ((((T.n k : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * f (s / (T.n k : ℝ)⁻¹)) •
              (exp ((((t i + s : ℝ) : ℂ) * Complex.I) • 𝓛.h k) * x i k *
                exp ((((-(t i + s) : ℝ) : ℂ) * Complex.I) • 𝓛.h k))).prod
          let b : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i)
            (adjoint J.toContinuousLinearMap ∘L a i ∘L J.toContinuousLinearMap)).prod
          (‖σ k y (J ξ) - J (b ξ)‖ < ε ∧ ‖σ k (star y) (J ξ) - J (adjoint b ξ)‖ < ε) ∧
            ‖j k (stageProjection Y _ y (adjoint (j k).toContinuousLinearMap (J ξ))) -
              J (b ξ)‖ < ε ∧
            ‖j k (stageProjection Y _ (star y) (adjoint (j k).toContinuousLinearMap (J ξ))) -
              J (adjoint b ξ)‖ < ε) ∧
    -- (7) the vacuum: `J Ω` is cyclic with a pure state, and it is the limit of the ground
    -- states of the rings
    (Set.centralizer (⋃ k, Set.range (σ k)) ⊆ Set.range (fun z : ℂ ↦ z • (1 : G →L[ℂ] G)) ∧
      Dense (⋃ k, Set.range fun a : StageAlgebra C Y (W.size k) ↦ σ k a (J A.vacuum)) ∧
      ∀ (ω : ∀ k, NeutralRing C Y (W.size k)) (E : ℕ → ℝ), (∀ k, ‖ω k‖ = 1) →
        (∀ k, stageProjection Y _ (𝓛.h k) (ω k) = (E k : ℂ) • ω k) →
        (∀ k, (E k : ℂ) • 1 ≤ stageProjection Y _ (𝓛.h k)) →
        Tendsto E atTop (𝓝 0) ∧
        (∃ θ : ℕ → ℂ, (∀ k, ‖θ k‖ = 1) ∧ Tendsto (fun k ↦ θ k • j k (ω k)) atTop
          (𝓝 (J A.vacuum))) ∧
        (∃ s : ℝ, 0 < s ∧ ∀ᶠ k in atTop, ∀ ψ : NeutralRing C Y (W.size k), ⟪ω k, ψ⟫_ℂ = 0 →
          (E k + s) * ‖ψ‖ ^ 2 ≤ (⟪ψ, stageProjection Y _ (𝓛.h k) ψ⟫_ℂ).re) ∧
        ∀ m (x : ∀ k, StageAlgebra C Y (W.size k)), (∀ k, m ≤ k → x (k + 1) = 𝓛.α k (x k)) →
          Tendsto (fun k ↦ ⟪ω k, stageProjection Y _ (x k) (ω k)⟫_ℂ) atTop
            (𝓝 ⟪J A.vacuum, σ m (x m) (J A.vacuum)⟫_ℂ)) ∧
    -- (8) rotations by whole groups, on the rings and represented
    ∃ ρ : ∀ k, unitary (StageAlgebra C Y (W.size k)),
      (∀ k, IsStageRotation Y Y' (W.size k) (ρ k)) ∧
      ∀ (q : ℕ → ℤ) (r : ℝ), Tendsto (fun k ↦ (q k : ℝ) * (1 / T.n k)) atTop (𝓝 r) → ∀ ξ,
        let r' := fun k ↦
          (((ρ k ^ (W.R k * W.m k)) ^ q k : unitary (StageAlgebra C Y (W.size k))) :
            StageAlgebra C Y (W.size k))
        Tendsto (fun k ↦ j k (stageProjection Y _ (r' k)
          (adjoint (j k).toContinuousLinearMap (J ξ)))) atTop (𝓝 (J ((Rot r : H →L[ℂ] H) ξ))) ∧
        Tendsto (fun k ↦ σ k (r' k) (J ξ)) atTop (𝓝 (J ((Rot r : H →L[ℂ] H) ξ)))

end CategoryTheory.Center
