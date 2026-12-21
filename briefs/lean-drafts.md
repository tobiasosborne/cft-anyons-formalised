# Lean drafts of definitions that are not yet in `lean/`

These drafts elaborate against the pinned Mathlib (checked by the advisor on 2026-12-20). They are the binding
form of the database entries named below, whose `lean_status` is `todo`. The Lean prover of the first module that
uses them writes them into `lean/CftAnyons/Defs/`, replaces every `sorry` (closure and linearity proofs only) and
changes nothing else. The orchestrator then sets the entries to `project`. Delete a draft from this file when its
definitions are merged.

## The spectral multiplier (PR114 §2)

Entry: `spectral-multiplier`. File: `Defs/SpectralMultiplier.lean`. First user: `spectral-multiplier`.

```lean
import Mathlib

open scoped InnerProduct InnerProductSpace ComplexConjugate
open ContinuousLinearMap Module

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    CompleteSpace H := FiniteDimensional.completeSpace ℂ H


noncomputable def spectralMultiplier {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ : ℝ → ℂ)
    (X : K' →L[ℂ] K) : K' →L[ℂ] K :=
  ∑ᶠ (a : ℝ) (b : ℝ), φ (a - b) • (cfc (fun x : ℝ ↦ if x = a then (1 : ℝ) else 0) D ∘L X ∘L
    cfc (fun x : ℝ ↦ if x = b then (1 : ℝ) else 0) D')
```
