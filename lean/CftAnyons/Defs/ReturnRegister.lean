/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.List.OfFn

/-! # Return-suppressing registers -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

/-- A return-suppressing register of length `n` for `(a, b, φ)`.
The inner product is conjugate-linear in its first slot and linear in its second slot.
An index `j : Fin k` is position `j.val + 1` in the word, so an even `j.val` uses `L₀`
and an odd `j.val` uses `L₁`. The factors are multiplied in increasing index order.
The factor with the largest index acts first on `e`. `db: return-register` -/
structure ReturnRegister (a b : ℝ) (φ : ℝ → ℂ) (n : ℕ) where
  space : Type
  [instNormedAddCommGroup : NormedAddCommGroup space]
  [instInnerProductSpace : InnerProductSpace ℂ space]
  [instFiniteDimensional : FiniteDimensional ℂ space]
  [instCompleteSpace : CompleteSpace space]
  e : space
  norm_e : ‖e‖ = 1
  L₀ : space →L[ℂ] space
  L₁ : space →L[ℂ] space
  selfAdjoint₀ : IsSelfAdjoint L₀
  selfAdjoint₁ : IsSelfAdjoint L₁
  bounds₀ : a • (1 : space →L[ℂ] space) ≤ L₀ ∧ L₀ ≤ b • (1 : space →L[ℂ] space)
  annihilates_e : L₁ e = 0
  bounds₁ :
    let p := (ℂ ∙ e).starProjection
    a • (1 - p) ≤ L₁ ∧ L₁ ≤ b • (1 - p)
  amplitude : ∀ t : ℝ, ⟪e, NormedSpace.exp ((Complex.I * t) • L₀) e⟫_ℂ = φ t
  word_bound : ∀ (k : ℕ), Odd k → k ≤ n → ∀ τ : Fin k → ℝ,
    ‖⟪e, (List.ofFn fun j ↦
      NormedSpace.exp ((Complex.I * τ j) • if Even j.val then L₀ else L₁)).prod e⟫_ℂ‖ ≤
      ∑ j, ‖φ (τ j)‖

attribute [instance] ReturnRegister.instNormedAddCommGroup ReturnRegister.instInnerProductSpace
  ReturnRegister.instFiniteDimensional ReturnRegister.instCompleteSpace

end CftAnyons
