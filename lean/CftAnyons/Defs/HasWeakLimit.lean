/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HeatLimit
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Weak limits of probe families on a heat limit -/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- A family of probes `B` on a heat limit `P` has weak limit `b` if the matrix elements of
the finite-stage operators, compared through the embeddings `P.emb i` and `P.limitEmb`,
converge along `l` to the matrix elements of `b`. Boundedness of `B` is not assumed here;
theorems using this predicate state it separately. `db: probe-family` -/
def HeatLimit.HasWeakLimit (P : HeatLimit l K G 𝓗) (B : ∀ i, K i →L[ℂ] K i)
    (b : 𝓗 →L[ℂ] 𝓗) : Prop :=
  ∀ ξ η : 𝓗, Tendsto (fun i ↦ ⟪P.limitEmb.toContinuousLinearMap η,
      (P.emb i).toContinuousLinearMap (B i
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ)))⟫_ℂ) l (𝓝 ⟪η, b ξ⟫_ℂ)

/-- The zero family of probes has weak limit `0`. `db: probe-family` -/
theorem HeatLimit.hasWeakLimit_zero (P : HeatLimit l K G 𝓗) :
    P.HasWeakLimit 0 0 := by
  intro ξ η
  simpa using tendsto_const_nhds (x := (0 : ℂ))

end CftAnyons
