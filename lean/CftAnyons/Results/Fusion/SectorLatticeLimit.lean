/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.SectorClauses
public import CftAnyons.Defs.SectorModel
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TwistMatching
public import CftAnyons.Defs.UnitSite

/-! PLACEHOLDER on the branch t3/uniform-inverse-sectors, never to be merged. The output `limit` of
sector-lattice-limit, word for word, with `sorry`. The real file comes from main. -/

public section

universe w v u

namespace CategoryTheory.Center

open ContinuousLinearMap Filter Topology
open MonoidalCategory ExactPairing CftAnyons
open NormedSpace (exp)
open scoped DaggerCategory InnerProductSpace ComplexOrder

theorem exists_sectorLatticeLimit {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)] {ζ : ι → Puncture C} (P : SectorProbe ζ)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} (F : FiniteSpinTower A Rot X₀)
    (hn : 2 ≤ F.n 0)
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    (hU : ∀ s x y, U s (x + y) = U s x * U s y) (hUc : ∀ s (ξ : K s), Continuous fun x ↦ (U s x : K s →L[ℂ] K s) ξ)
    {X : ∀ s, K s →L[ℂ] K s} (hX : ∀ s (t : ℝ), 0 < t → extendedTraceNorm (X s ^ t) ≠ ⊤)
    {spin : ι → ℝ} (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s)) (hζ : IsTwistMatching ζ spin)
    (W : SectorSchedule D.obj.1 P F.n F.d F.c) :
    ∃ (𝓛 : SectorModel D.obj.1 D'.obj.1 P F T W)
      (G : ι → Type v) (_ : ∀ s, NormedAddCommGroup (G s)) (_ : ∀ s, InnerProductSpace ℂ (G s))
      (_ : ∀ s, CompleteSpace (G s))
      (j : ∀ s k, RingSpace (ζ s).obj.obj (ζ s).dual D.obj.1 (W.size k) →ₗᵢ[ℂ] G s) (J : ∀ s, K s →ₗᵢ[ℂ] G s)
      (σ : ∀ s k, StageAlgebra C D.obj.1 (W.size k) →⋆ₐ[ℂ] (G s →L[ℂ] G s)),
      (∀ s, IsSectorScalingLimit (O := 𝓛.obs s) 𝓛.h (X s) (j s) (J s) (σ s)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ p : Puncture C,
        -ε • (1 : RingSpace p.obj.obj p.dual D.obj.1 (W.size k) →L[ℂ] _) ≤ stagePunctureProjection p D.obj.1 _ (𝓛.h k)) ∧
      (∀ s (t₀ : ℝ) (ξ : K s) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ t₀ →
        ‖σ s k (exp (((t : ℂ) * Complex.I) • 𝓛.h k)) (J s ξ) - J s (stripUnitary (X s) t ξ)‖ < ε) ∧
      ∃ ρ : ∀ k, unitary (StageAlgebra C D.obj.1 (W.size k)), (∀ k, IsStageRotation D.obj.1 D'.obj.1 _ (ρ k)) ∧
        ∀ s (q : ℕ → ℤ) (u : ℝ), Tendsto (fun k ↦ (q k : ℝ) * (1 / F.n k)) atTop (𝓝 u) → ∀ ξ,
          Tendsto (fun k ↦ σ s k (((ρ k ^ (W.R k * W.m k)) ^ q k : unitary (StageAlgebra C D.obj.1 (W.size k))) :
            StageAlgebra C D.obj.1 (W.size k)) (J s ξ)) atTop (𝓝 (J s ((U s u : K s →L[ℂ] K s) ξ))) := by
  sorry

end CategoryTheory.Center
