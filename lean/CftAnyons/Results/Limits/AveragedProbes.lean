/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.SmearedProbe
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TimeTranslate
public import CftAnyons.ForMathlib.CfcIsometryComp
public import CftAnyons.Results.Limits.HeatFunctions
public import CftAnyons.Results.Limits.OutputWords
public import CftAnyons.Results.Limits.SmearedProbe
public import CftAnyons.Results.Limits.StripGeneratorCalculus
public import CftAnyons.Results.Limits.TimeResolution

/-! # Probes averaged over a vanishing time window

Along a heat limit over `ℕ`, let the bounded probes `B k` converge with their adjoints on the limit
space to an operator `A` of the comparison space. Their averages over the time window of width `ε k`
against an integrable function `f` converge in full output to the compression `J† A J`, together
with their time translates, uniformly for bounded times. The widths must tend to `0` so slowly that
the averaged evolution tends to the projection `J J†`. If `f` has integral one, such widths exist,
and one choice serves all probes.

In a short window the evolution on the right of the probe does not move the physical vector, so the
average acts on the output of the probe only, and there it removes the part outside the limit space.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped InnerProduct

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
  [∀ k, InnerProductSpace ℂ (K k)] [∀ k, FiniteDimensional ℂ (K k)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- Let the probes `B k` be bounded and converge with their adjoints on the limit space to `A`, and
let the averaged evolutions at the widths `ε k → 0` tend strongly to the projection onto the limit
space, for the kernel `f` and for its conjugate. Then the averaged probes converge in full output to
the compression of `A`, with their time translates, uniformly for bounded times.
`module: averaged-probes.average` -/
theorem HeatLimit.fullOutput_averaged (P : HeatLimit atTop K G 𝓗) (f : ℝ → ℂ) (hf : Integrable f)
    (ε : ℕ → ℝ) (hε0 : ∀ k, 0 < ε k) (hε : Tendsto ε atTop (𝓝 0))
    (hres : ∀ ζ : G, Tendsto (fun k ↦ P.emb k (∫ t, ((ε k : ℂ)⁻¹ * f (t / ε k)) •
          stripUnitary (P.heat k) t (((P.emb k).toContinuousLinearMap†) ζ)))
        atTop (𝓝 (P.limitEmb ((P.limitEmb.toContinuousLinearMap†) ζ))))
    (hres' : ∀ ζ : G, Tendsto (fun k ↦ P.emb k (∫ t, ((ε k : ℂ)⁻¹ * starRingEnd ℂ (f (t / ε k))) •
          stripUnitary (P.heat k) t (((P.emb k).toContinuousLinearMap†) ζ)))
        atTop (𝓝 (P.limitEmb ((P.limitEmb.toContinuousLinearMap†) ζ))))
    (B : ∀ k, K k →L[ℂ] K k) (M : ℝ) (hM : ∀ k, ‖B k‖ ≤ M) (A : G →L[ℂ] G)
    (hA : ∀ ξ : 𝓗, Tendsto (fun k ↦ P.emb k (B k (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))))
        atTop (𝓝 (A (P.limitEmb ξ))))
    (hA' : ∀ ξ : 𝓗, Tendsto
        (fun k ↦ P.emb k (((B k)†) (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))))
        atTop (𝓝 ((A†) (P.limitEmb ξ))))
    (T : ℝ) :
    P.FullOutput (Θ := Set.Icc (-T) T)
      (fun t k ↦ timeTranslate (P.heat k) t
        (smearedProbe (P.heat k) (B k) (fun s ↦ (ε k : ℂ)⁻¹ * f (s / ε k))))
      (fun t ↦ timeTranslate P.limitHeat t
        (P.limitEmb.toContinuousLinearMap† ∘L A ∘L P.limitEmb.toContinuousLinearMap)) := by
  sorry

/-- For an integrable function `f` of integral one there is one sequence of widths `ε₀ k → 0` such
that the averages of all bounded probes that converge with their adjoints on the limit space, at any
widths `ε k → 0` with `ε₀ k ≤ ε k`, converge in full output to the compression of the limit, with
their time translates, uniformly for bounded times. `module: averaged-probes.exists` -/
theorem HeatLimit.exists_fullOutput_averaged (P : HeatLimit atTop K G 𝓗) (f : ℝ → ℂ)
    (hf : Integrable f) (hf1 : ∫ u, f u = 1) :
    ∃ ε₀ : ℕ → ℝ, (∀ k, 0 < ε₀ k) ∧ Tendsto ε₀ atTop (𝓝 0) ∧
      ∀ ε : ℕ → ℝ, (∀ k, ε₀ k ≤ ε k) → Tendsto ε atTop (𝓝 0) →
        ∀ (B : ∀ k, K k →L[ℂ] K k) (M : ℝ) (A : G →L[ℂ] G), (∀ k, ‖B k‖ ≤ M) →
          (∀ ξ : 𝓗, Tendsto
            (fun k ↦ P.emb k (B k (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))))
            atTop (𝓝 (A (P.limitEmb ξ)))) →
          (∀ ξ : 𝓗, Tendsto
            (fun k ↦ P.emb k (((B k)†) (((P.emb k).toContinuousLinearMap†) (P.limitEmb ξ))))
            atTop (𝓝 ((A†) (P.limitEmb ξ)))) →
          ∀ T : ℝ, P.FullOutput (Θ := Set.Icc (-T) T)
            (fun t k ↦ timeTranslate (P.heat k) t
              (smearedProbe (P.heat k) (B k) (fun s ↦ (ε k : ℂ)⁻¹ * f (s / ε k))))
            (fun t ↦ timeTranslate P.limitHeat t
              (P.limitEmb.toContinuousLinearMap† ∘L A ∘L P.limitEmb.toContinuousLinearMap)) := by
  sorry

end CftAnyons
