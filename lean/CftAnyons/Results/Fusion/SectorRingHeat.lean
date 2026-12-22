/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.SectorModel
public import CftAnyons.Defs.TwistMatching

/-! # Heat of the ring Hamiltonian at the listed punctures

PLACEHOLDER: only statements of `sector-ring-heat`, copied from its interface. -/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons ContinuousLinearMap Filter Topology
open NormedSpace (exp)

/-- Placeholder. `module: sector-ring-heat.lower` -/
theorem CategoryTheory.Center.sectorSite_lower {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {ζ : ι → Puncture C} {P : SectorProbe ζ}
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ} (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
    (W : SectorSchedule Y P F.n F.d F.c) (hn : 2 ≤ F.n 0) {h : ∀ k, StageAlgebra C Y (W.size k)}
    (hh : ∀ k, IsSectorSiteHamiltonian Y Y' (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
      (Nat.mul_assoc _ _ _) (W.letters k) (fun s ↦ markPhase (spin s) (F.n k * W.R k)) (fun s ↦ (T s).E k) (h k))
    (hsa : ∀ k, IsSelfAdjoint (h k)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ p : Puncture C,
    -ε • (1 : RingSpace p.obj.obj p.dual Y (W.size k) →L[ℂ] _) ≤ stagePunctureProjection p Y _ (h k) := by
  sorry

/-- Placeholder. `module: sector-ring-heat.bound` -/
theorem CategoryTheory.Center.sectorSite_bound {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {ζ : ι → Puncture C} {P : SectorProbe ζ}
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ} (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
    (W : SectorSchedule Y P F.n F.d F.c) (hn : 2 ≤ F.n 0) {h : ∀ k, StageAlgebra C Y (W.size k)}
    (hh : ∀ k, IsSectorSiteHamiltonian Y Y' (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
      (Nat.mul_assoc _ _ _) (W.letters k) (fun s ↦ markPhase (spin s) (F.n k * W.R k)) (fun s ↦ (T s).E k) (h k))
    (hsa : ∀ k, IsSelfAdjoint (h k)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ c : ℝ, ∀ k, ‖exp ((-t : ℂ) • h k)‖ ≤ c := by
  sorry

/-- Placeholder. `module: sector-ring-heat.heat` -/
theorem CategoryTheory.Center.sectorSite_heat {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {ζ : ι → Puncture C} {P : SectorProbe ζ}
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ} (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
    (W : SectorSchedule Y P F.n F.d F.c) (hn : 2 ≤ F.n 0) {h : ∀ k, StageAlgebra C Y (W.size k)}
    (hh : ∀ k, IsSectorSiteHamiltonian Y Y' (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
      (Nat.mul_assoc _ _ _) (W.letters k) (fun s ↦ markPhase (spin s) (F.n k * W.R k)) (fun s ↦ (T s).E k) (h k))
    (hζ : IsTwistMatching ζ spin) (s : ι) (hX : ∀ t : ℝ, 0 < t → extendedTraceNorm (X s ^ t) ≠ ⊤)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k ↦ extendedTraceNorm (exp ((-t : ℂ) • stagePunctureProjection (ζ s) Y _ (h k)) -
      (W.code spin k s ∘L (T s).T k) ∘L (X s ^ t) ∘L adjoint (W.code spin k s ∘L (T s).T k))) atTop (𝓝 0) := by
  sorry

/-- Placeholder. `module: sector-ring-heat.rotation` -/
theorem CategoryTheory.Center.sectorSite_rotation {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {ζ : ι → Puncture C} {P : SectorProbe ζ}
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ} (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
    (W : SectorSchedule Y P F.n F.d F.c)
    (hζ : IsTwistMatching ζ spin) (s : ι) (k : ℕ) :
    (ringOp (ζ s).dual (ringRotation (ζ s).obj.obj Y Y' (W.size k)).toLinearMap ^ (W.R k * W.m k)) ∘L
        (W.code spin k s ∘L (T s).T k) =
      (W.code spin k s ∘L (T s).T k) ∘L (U s (1 / F.n k) : K s →L[ℂ] K s) := by
  sorry
