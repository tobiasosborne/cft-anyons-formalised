/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockOperator

/-!
# Diagonal operators on finite Hilbert sums
Families of operators act blockwise on a finite Hilbert sum, and finitely many representations of
one algebra add up to a representation on the sum.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap

namespace CftAnyons

/-! ### Finite Hilbert sums -/

section diagonal
variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ s, NormedAddCommGroup (G s)]
  [∀ s, InnerProductSpace ℂ (G s)] [∀ s, CompleteSpace (G s)]

/-- The block-diagonal operators on a finite Hilbert sum, as a star homomorphism on the families
of operators. The operator of a family is `blockDiag`. `db: diagonal-operators` -/
def diagonalOp : (∀ s, G s →L[ℂ] G s) →⋆ₐ[ℂ] (PiLp 2 G →L[ℂ] PiLp 2 G) where
  toFun := blockDiag
  map_one' := by ext; rfl
  map_mul' S T := by ext; rfl
  map_zero' := by ext; rfl
  map_add' S T := by ext; rfl
  commutes' c := by ext; rfl
  map_star' T := (blockDiag_adjoint T).symm

/-- The operator of a family is the block-diagonal one. `db: diagonal-operators` -/
@[simp]
theorem diagonalOp_eq_blockDiag (T : ∀ s, G s →L[ℂ] G s) : diagonalOp T = blockDiag T := rfl

/-- The direct sum of finitely many representations of one algebra. `db: sum-representation` -/
def sumRep {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] (σ : ∀ s, 𝔄 →⋆ₐ[ℂ] (G s →L[ℂ] G s)) :
    𝔄 →⋆ₐ[ℂ] (PiLp 2 G →L[ℂ] PiLp 2 G) where
  toFun a := diagonalOp fun s ↦ σ s a
  map_one' := (congrArg diagonalOp (funext fun s ↦ map_one (σ s))).trans (map_one diagonalOp)
  map_mul' a b := (congrArg diagonalOp (funext fun s ↦ map_mul (σ s) a b)).trans (map_mul diagonalOp
      _ _)
  map_zero' := (congrArg diagonalOp (funext fun s ↦ map_zero (σ s))).trans (map_zero diagonalOp)
  map_add' a b := (congrArg diagonalOp (funext fun s ↦ map_add (σ s) a b)).trans (map_add diagonalOp
      _ _)
  commutes' c := (congrArg diagonalOp (funext fun s ↦ (σ s).commutes c)).trans ((diagonalOp (G :=
      G)).commutes c)
  map_star' a := (congrArg diagonalOp (funext fun s ↦ map_star (σ s) a)).trans (map_star diagonalOp
      _)
end diagonal

end CftAnyons
