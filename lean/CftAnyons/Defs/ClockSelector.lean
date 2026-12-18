/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockOperator
public import CftAnyons.Defs.ClockEdges
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The clock selector and mark hopping -/

@[expose] public section

namespace CftAnyons

noncomputable section

variable {Q : Type*} {n : ℕ} [Fintype Q] [DecidableEq Q]
variable {F : (Fin n → ClockLetter Q n) → Type*} [∀ w, NormedAddCommGroup (F w)]
  [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
  [∀ e, InnerProductSpace ℂ (M e)] [∀ e, CompleteSpace (M e)]


/-- The difference between the target image and weighted source image of a clock move.
`db: move-row` -/
def moveRow (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e) (e : MoveEdge Q n) :
    PiLp 2 F →L[ℂ] M e :=
  β e ∘L PiLp.proj 2 F e.tgt - (e.weight δ : ℂ) • (α e ∘L PiLp.proj 2 F e.src)

/-- The violation cost plus the sum of the squares of all clock move rows. `db: clock-selector` -/
def clockSelector (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e) :
    PiLp 2 F →L[ℂ] PiLp 2 F :=
  blockDiag (fun w ↦ (violationCount w : ℂ) • 1) +
    ∑ e, ContinuousLinearMap.adjoint (moveRow δ α β e) ∘L moveRow δ α β e

/-- The mark-count cost and chemical potential, minus the hops and their adjoints.
`db: mark-hopping` -/
def markHopping (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) :
    PiLp 2 F →L[ℂ] PiLp 2 F :=
  blockDiag (fun w ↦
    ((2 * (markCount w : ℝ) - ((markCount w : ℝ) - 1) / (n : ℝ) ^ 2 : ℝ) : ℂ) • 1) -
    ∑ e : HopEdge Q n, (p e.1.2.2 • blockOp e.src e.tgt (h e) +
      ContinuousLinearMap.adjoint (p e.1.2.2 • blockOp e.src e.tgt (h e)))

end

end CftAnyons
