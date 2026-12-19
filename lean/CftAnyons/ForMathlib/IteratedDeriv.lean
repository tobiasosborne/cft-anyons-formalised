/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Support and linear postcomposition of iterated derivatives -/

@[expose] public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Iterated derivatives are supported in the topological support of the original function. -/
theorem tsupport_iteratedDeriv_subset {f : 𝕜 → E} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

/-- Iterated derivatives commute with postcomposition by a continuous linear map. -/
theorem ContinuousLinearMap.comp_iteratedDeriv (L : E →L[𝕜] F) {f : 𝕜 → E} (n : ℕ)
    (hf : ContDiff 𝕜 n f) : iteratedDeriv n (L ∘ f) = L ∘ iteratedDeriv n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih (hf.of_le (by exact_mod_cast n.le_succ)), iteratedDeriv_succ]
    funext x
    exact (L.hasFDerivAt.comp_hasDerivAt x
      (hf.differentiable_iteratedDeriv n (by exact_mod_cast n.lt_succ_self) x).hasDerivAt).deriv
