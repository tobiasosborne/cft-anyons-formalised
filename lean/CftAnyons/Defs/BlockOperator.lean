/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # Block operators on finite Hilbert sums -/

@[expose] public section

namespace CftAnyons

noncomputable section

variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace ℂ (F i)]

variable [DecidableEq ι] in
/-- An operator reading the `a` component and writing only the `b` component.
`db: block-operator` -/
def blockOp (a b : ι) (T : F a →L[ℂ] F b) : PiLp 2 F →L[ℂ] PiLp 2 F :=
  (PiLp.continuousLinearEquiv 2 ℂ F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ F b ∘L T ∘L PiLp.proj 2 F a

/-- The operator acting by `T i` on each component `i` separately. `db: block-diagonal` -/
def blockDiag (T : ∀ i, F i →L[ℂ] F i) : PiLp 2 F →L[ℂ] PiLp 2 F :=
  (PiLp.continuousLinearEquiv 2 ℂ F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.piMap T ∘L (PiLp.continuousLinearEquiv 2 ℂ F).toContinuousLinearMap

end

end CftAnyons
