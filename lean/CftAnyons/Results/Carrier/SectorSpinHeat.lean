/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.SectorSpins
public import CftAnyons.Defs.TraceNorm

/-! # PLACEHOLDER of the module `sector-spin-heat`: statements copied from its interface, without proofs -/

@[expose] public section

noncomputable section

universe v u

set_option linter.style.longLine false

open CftAnyons
open ContinuousLinearMap Filter Topology
open NormedSpace (exp)
open scoped InnerProductSpace

namespace CftAnyons

/-- PLACEHOLDER. `module: sector-spin-heat.trace` -/
theorem SectorSpins.exists_trace_exp_le {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)} {X : K →L[ℂ] K} {spin : ℝ}
    (T : SectorSpins F π U X spin) {t : ℝ} (ht : 0 < t) (hX : extendedTraceNorm (X ^ t) ≠ ⊤) :
    ∃ M : ℝ, ∀ k, (LinearMap.trace ℂ (SpinWords (F.n k) (F.d k))
      (exp (-t • T.E k) : SpinWords (F.n k) (F.d k) →L[ℂ] SpinWords (F.n k) (F.d k))).re ≤ M := by
  sorry

end CftAnyons

namespace CftAnyons

/-- PLACEHOLDER. `module: sector-spin-heat.heat` -/
theorem SectorSpins.tendsto_heat {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)} {X : K →L[ℂ] K} {spin : ℝ}
    (T : SectorSpins F π U X spin) {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℂ (E k)] [∀ k, FiniteDimensional ℂ (E k)] [∀ k, CompleteSpace (E k)]
    (D : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] E k) (hD : ∀ k, adjoint (D k) ∘L D k = 1)
    (B : ∀ k, E k →L[ℂ] E k) {t : ℝ} (ht : 0 < t)
    (hB : Tendsto (fun k ↦ traceNorm (B k - D k ∘L exp (-t • T.E k) ∘L adjoint (D k))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ extendedTraceNorm (B k - (D k ∘L T.T k) ∘L (X ^ t) ∘L adjoint (D k ∘L T.T k))) atTop (𝓝 0) := by
  sorry

end CftAnyons
