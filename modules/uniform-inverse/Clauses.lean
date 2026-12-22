import CftAnyons.Results.Fusion.LatticeVacuumLimit
import CftAnyons.Results.Limits.ScalingLimitProducts
import CftAnyons.Results.Limits.ScalingLimitVacuum

open ContinuousLinearMap Filter Topology MeasureTheory
open NormedSpace (exp)
open scoped InnerProductSpace

noncomputable section
universe v u
namespace CftAnyons

/-- `reducing-products.words`: L57 §2 for fixed operators of the limit space that commute with the projection to the
physical space, for the represented dynamics. No lattice element is needed: this is the clause of L94 on the reducing
representatives, which lie in `M(I)` and not in a stage algebra. -/
theorem IsVacuumScalingLimit.tendsto_reducing_words
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) {m : ℕ} (Z : Fin m → G →L[ℂ] G)
    (hZ : ∀ i, Commute (Z i) (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap))
    (T : ℝ) (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ T) →
      let y : G →L[ℂ] G := (List.ofFn fun i ↦ σ k (exp (((t i : ℂ) * Complex.I) • h k)) * Z i *
        σ k (exp (((-t i : ℂ) * Complex.I) • h k))).prod
      let b : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i)
        (adjoint J.toContinuousLinearMap ∘L Z i ∘L J.toContinuousLinearMap)).prod
      ‖y (J ξ) - J (b ξ)‖ < ε ∧ ‖adjoint y (J ξ) - J (adjoint b ξ)‖ < ε := by
  sorry
end CftAnyons

namespace CategoryTheory.Center
open CategoryTheory MonoidalCategory ExactPairing CftAnyons

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
  [IsUnitaryFusionCategory C]

/-- `lattice-realisation-clauses.clauses`: the clauses of L94 §1, one by one, for one lattice realisation. -/
theorem IsLatticeRealised.clauses {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y']
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (hdyn : NetDynamics A.vacuum Rot X) (hA : IsLatticeRealised Y Y' A Rot X) :
    ∃ (T : FiniteSpinTower A Rot X) (W : LatticeSchedule Y T.n T.d T.c) (𝓛 : LatticeVacuumModel Y Y' T W)
      (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
      (σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)),
      -- (1) the rings grow and the range of the terms is logarithmic
      (StrictMono W.size ∧ (∀ k, ((2 * W.m k : ℕ) : ℝ) ≤ 2 * W.logBound * (1 + Real.log (W.size k))) ∧
        Tendsto (fun k ↦ ((2 * W.m k : ℕ) : ℝ) / W.size k) atTop (𝓝 0)) ∧
      -- (2) both heats and the interval algebras
      IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ ∧
      -- (3) both real-time evolutions, locally uniformly in time
      (∀ (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ S →
        ‖j k (exp (((t : ℂ) * Complex.I) • stageProjection Y _ (𝓛.h k))
          (adjoint (j k).toContinuousLinearMap (J ξ))) - J (stripUnitary X t ξ)‖ < ε ∧
        ‖σ k (exp (((t : ℂ) * Complex.I) • 𝓛.h k)) (J ξ) - J (stripUnitary X t ξ)‖ < ε) ∧
      -- (4) products of the reducing representatives, with adjoints: every family of net operators has them
      (∀ (m : ℕ) (I : Fin m → ProperArc) (a : Fin m → H →L[ℂ] H), (∀ i, a i ∈ A.algebras (I i)) →
        ∃ Z : Fin m → G →L[ℂ] G, (∀ i, Z i ∈ 𝓛.loc.eventualSupport σ (I i)) ∧
          (∀ i, Commute (Z i) (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap)) ∧
          ∀ (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ S) →
            let y : G →L[ℂ] G := (List.ofFn fun i ↦ σ k (exp (((t i : ℂ) * Complex.I) • 𝓛.h k)) * Z i *
              σ k (exp (((-t i : ℂ) * Complex.I) • 𝓛.h k))).prod
            let b : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i) (a i)).prod
            ‖y (J ξ) - J (b ξ)‖ < ε ∧ ‖adjoint y (J ξ) - J (adjoint b ξ)‖ < ε) ∧
      -- (5) the same with lattice observables supported in any slightly larger arc
      (∀ (m : ℕ) (I I' : Fin m → ProperArc) (a : Fin m → H →L[ℂ] H), (∀ i, (I i).CompactlyInside (I' i)) →
        (∀ i, a i ∈ A.algebras (I i)) →
        ∃ (x : Fin m → ∀ k, StageAlgebra C Y (W.size k)) (M : ℝ), (∀ i k, ‖x i k‖ ≤ M) ∧
          (∀ i, ∀ᶠ k in atTop, x i k ∈ 𝓛.loc.arc k (I' i)) ∧
          ∀ (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ S) →
            let y : StageAlgebra C Y (W.size k) := (List.ofFn fun i ↦ exp (((t i : ℂ) * Complex.I) • 𝓛.h k) *
              x i k * exp (((-t i : ℂ) * Complex.I) • 𝓛.h k)).prod
            let b : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i) (a i)).prod
            ‖σ k y (J ξ) - J (b ξ)‖ < ε ∧ ‖σ k (star y) (J ξ) - J (adjoint b ξ)‖ < ε) ∧
      -- (6) arbitrary fixed bounded lattice observables after an average over times of order 1/n
      (∀ f : ℝ → ℂ, Integrable f → ∫ s, f s = 1 → ∀ (m p : ℕ) (x : Fin m → StageAlgebra C Y (W.size p))
        (S : ℝ) (ξ : H) (ε : ℝ), 0 < ε →
        ∀ xs : Fin m → ∀ k, StageAlgebra C Y (W.size k), (∀ i, xs i p = x i) →
          (∀ i k, p ≤ k → xs i (k + 1) = 𝓛.α k (xs i k)) →
          ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ S) →
          let y : StageAlgebra C Y (W.size k) := (List.ofFn fun i ↦ ∫ s : ℝ, (((T.n k : ℝ) : ℂ) * f (T.n k * s)) •
            (exp ((((t i + s : ℝ) : ℂ) * Complex.I) • 𝓛.h k) * xs i k *
              exp ((((-(t i + s) : ℝ) : ℂ) * Complex.I) • 𝓛.h k))).prod
          let b : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i)
            (adjoint J.toContinuousLinearMap ∘L σ p (x i) ∘L J.toContinuousLinearMap)).prod
          ‖σ k y (J ξ) - J (b ξ)‖ < ε ∧ ‖σ k (star y) (J ξ) - J (adjoint b ξ)‖ < ε) ∧
      -- (7) the vacuum: the limit space is the space of the vacuum J Ω of the observable limit, which is pure
      (Set.centralizer (⋃ k, Set.range (σ k)) ⊆ Set.range (fun z : ℂ ↦ z • (1 : G →L[ℂ] G)) ∧
        Dense (⋃ k, Set.range fun a : StageAlgebra C Y (W.size k) ↦ σ k a (J A.vacuum))) ∧
      -- (8) rotations by whole groups
      ∃ ρ : ∀ k, unitary (StageAlgebra C Y (W.size k)), (∀ k, IsStageRotation Y Y' (W.size k) (ρ k)) ∧
        ∀ (q : ℕ → ℤ) (r : ℝ), Tendsto (fun k ↦ (q k : ℝ) * (1 / T.n k)) atTop (𝓝 r) → ∀ ξ,
          Tendsto (fun k ↦ σ k (((ρ k ^ (W.R k * W.m k)) ^ q k : unitary (StageAlgebra C Y (W.size k))) :
            StageAlgebra C Y (W.size k)) (J ξ)) atTop (𝓝 (J ((Rot r : H →L[ℂ] H) ξ))) := by
  sorry
end CategoryTheory.Center
