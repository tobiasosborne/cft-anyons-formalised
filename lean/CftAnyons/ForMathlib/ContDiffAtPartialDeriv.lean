/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Partial derivatives of a family of functions of one variable

If `(s, t) ↦ F s t` is smooth at a point, then so are its partial derivatives in `t`. So on a set of
parameters `s` where the family is smooth, the derivatives in `t` are jointly continuous. -/

@[expose] public section

open scoped ContDiff

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {F : E → 𝕜 → G}

/-- The partial derivative in the last variable of a function that is smooth at a point is smooth
there. -/
theorem ContDiffAt.deriv_right {p : E × 𝕜}
    (h : ContDiffAt 𝕜 ∞ (fun q : E × 𝕜 ↦ F q.1 q.2) p) :
    ContDiffAt 𝕜 ∞ (fun q : E × 𝕜 ↦ deriv (F q.1) q.2) p := by
  have h' : ContDiffAt 𝕜 ∞ (Function.uncurry fun (q : E × 𝕜) (t : 𝕜) ↦ F q.1 t) (p, p.2) :=
    ContDiffAt.comp (g := fun q : E × 𝕜 ↦ F q.1 q.2) (f := fun q : (E × 𝕜) × 𝕜 ↦ (q.1.1, q.2))
      (p, p.2) h (by fun_prop)
  exact (h'.fderiv contDiffAt_snd (by simp)).clm_apply contDiffAt_const

/-- All partial derivatives in the last variable of a function that is smooth at a point are smooth
there. -/
theorem ContDiffAt.iteratedDeriv_right {p : E × 𝕜}
    (h : ContDiffAt 𝕜 ∞ (fun q : E × 𝕜 ↦ F q.1 q.2) p) (j : ℕ) :
    ContDiffAt 𝕜 ∞ (fun q : E × 𝕜 ↦ iteratedDeriv j (F q.1) q.2) p := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ j ih =>
    simpa only [iteratedDeriv_succ] using ih.deriv_right (F := fun s ↦ iteratedDeriv j (F s))

/-- For a family that is smooth at the points of `S × 𝕜`, the derivatives in the last variable are
jointly continuous on `S × 𝕜`. -/
theorem continuous_iteratedDeriv_of_contDiffAt {S : Set E}
    (h : ∀ s ∈ S, ∀ t : 𝕜, ContDiffAt 𝕜 ∞ (fun p : E × 𝕜 ↦ F p.1 p.2) (s, t)) (j : ℕ) :
    Continuous fun p : S × 𝕜 ↦ iteratedDeriv j (F p.1) p.2 :=
  continuous_iff_continuousAt.mpr fun p ↦
    ((h p.1 p.1.2 p.2).iteratedDeriv_right j).continuousAt.comp
      (f := fun p : S × 𝕜 ↦ ((p.1 : E), p.2)) (by fun_prop)
