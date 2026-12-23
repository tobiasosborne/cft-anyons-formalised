/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StaticChain
public import CftAnyons.ForMathlib.SiteOperator

/-!
# The matrices of the chain Hamiltonian

A matrix on one or two letters of the chain that is a sum of products is placed as a sum of products
of operators on one letter. The site and bond matrices of the chain Hamiltonian are such sums.
-/

public section

open Matrix

namespace CftAnyons

variable {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

section Placement

variable {N : ℕ} [NeZero N]

/-- A one-letter matrix on the chain is placed after its transposition.
Auxiliary to `module: static-chain.main`. -/
theorem chainAt_one (t : Matrix (Fin 1 → ChainLetter X S) (Fin 1 → ChainLetter X S) ℂ)
    (j : ZMod N) : chainAt 1 t j = siteOp j (of fun p q ↦ t (fun _ ↦ q) fun _ ↦ p) := by
  rw [siteOp_apply]
  refine congrArg (toEuclideanCLM (𝕜 := ℂ)) ?_
  ext y x
  simp [siteMatrix]

/-- A two-letter matrix that is a sum of products is placed after its transposition.
Auxiliary to `module: static-chain.main`. -/
theorem chainAt_two {κ : Type*} [Fintype κ]
    (t : Matrix (Fin 2 → ChainLetter X S) (Fin 2 → ChainLetter X S) ℂ)
    (A B : κ → Matrix (ChainLetter X S) (ChainLetter X S) ℂ)
    (ht : ∀ p q, t p q = ∑ α, A α (q 0) (p 0) * B α (q 1) (p 1)) {j j' : ZMod N} (hj' : j + 1 = j')
    (hj : j ≠ j') : chainAt 2 t j = ∑ α, siteOp j (A α) * siteOp j' (B α) := by
  subst hj'
  simp only [siteOp_mul_siteOp hj]
  refine (congrArg (toEuclideanCLM (𝕜 := ℂ)) ?_).trans (map_sum _ _ _)
  ext y x
  refine Eq.trans ?_ (Matrix.sum_apply _ _ _ _).symm
  by_cases h : ∀ i, i ≠ j → i ≠ j + 1 → y i = x i
  · simp only [of_apply, ite_eq_left h, ← ht]
    exact ite_eq_left (by simpa [Fin.forall_fin_two] using h)
  · simp only [of_apply, ite_eq_right h, Finset.sum_const_zero]
    exact ite_eq_right (by simpa [Fin.forall_fin_two] using h)

end Placement

section Matrices

variable (P Q : S → Matrix X X ℂ) (τ : ℝ)

omit [DecidableEq X] [DecidableEq S] in
private theorem spin_mul (A B : Matrix X X ℂ) :
    (fromBlocks A 0 0 0 : Matrix (ChainLetter X S) (ChainLetter X S) ℂ) * fromBlocks B 0 0 0 =
      fromBlocks (A * B) 0 0 0 := by
  rw [fromBlocks_multiply]; simp

omit [DecidableEq X] in
/-- The site matrix on the spins, transposed.
Auxiliary to `module: static-chain.main`. -/
theorem chainSite_zero (R : ℕ) :
    (of fun p q ↦ chainSite R P Q τ 0 (fun _ ↦ q) fun _ ↦ p) =
    ((τ ^ 2 * ((R : ℝ) - 1) / 2 : ℝ) : ℂ) • ∑ α,
      ((fromBlocks (P α) 0 0 0 : Matrix (ChainLetter X S) (ChainLetter X S) ℂ) *
        fromBlocks (P α) 0 0 0 + fromBlocks (Q α) 0 0 0 * fromBlocks (Q α) 0 0 0) := by
  simp only [spin_mul]
  ext p q
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.add_apply]
  rcases p with y | _ | β <;> rcases q with x | _ | γ <;> simp [chainSite]

/-- The site matrix on the registers, transposed.
Auxiliary to `module: static-chain.main`. -/
theorem chainSite_succ (R i : ℕ) :
    (of fun p q ↦ chainSite R P Q τ (i + 1) (fun _ ↦ q) fun _ ↦ p) = ∑ α, 2 •
      ((single (.inr (some α)) (.inr none) 1 : Matrix (ChainLetter X S) (ChainLetter X S) ℂ) *
        single (.inr none) (.inr (some α)) 1) := by
  simp only [single_mul_single_same]
  ext p q
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply]
  rcases p with y | _ | β <;> rcases q with x | _ | γ <;>
    simp [chainSite, single_apply, eq_comm, ite_and]

omit [Fintype X] in
/-- The bond matrix between a spin and the first register.
Auxiliary to `module: static-chain.main`. -/
theorem chainBond_zero (R : ℕ) (hR : R ≠ 1) (p q) : chainBond R P Q τ 0 p q =
    ∑ α, (((τ * √(R / 2) : ℝ) : ℂ) • fromBlocks (P α) 0 0 0 :
      Matrix (ChainLetter X S) (ChainLetter X S) ℂ) (q 0) (p 0) *
      (single (.inr none) (.inr (some α)) 1 + single (.inr (some α)) (.inr none) 1 :
        Matrix (ChainLetter X S) (ChainLetter X S) ℂ) (q 1) (p 1) := by
  unfold chainBond
  simp only [Matrix.add_apply, Matrix.smul_apply]
  generalize p 0 = p0; generalize p 1 = p1; generalize q 0 = q0; generalize q 1 = q1
  rcases p0 with x | _ | β <;> rcases q0 with y | _ | γ <;> rcases p1 with x' | _ | β' <;>
    rcases q1 with y' | _ | γ' <;> simp [single_apply, hR.symm]

omit [Fintype X] in
/-- The bond matrix between the last register and the next spin.
Auxiliary to `module: static-chain.main`. -/
theorem chainBond_last (R : ℕ) (hR : R ≠ 0) (p q) : chainBond (R + 1) P Q τ R p q =
    ∑ α, (single (.inr none) (.inr (some α)) 1 + single (.inr (some α)) (.inr none) 1 :
        Matrix (ChainLetter X S) (ChainLetter X S) ℂ) (q 0) (p 0) *
      (-((τ * √((R + 1 : ℕ) / 2) : ℝ) : ℂ) • fromBlocks (Q α) 0 0 0 :
        Matrix (ChainLetter X S) (ChainLetter X S) ℂ) (q 1) (p 1) := by
  unfold chainBond
  simp only [Matrix.add_apply, Matrix.smul_apply]
  generalize p 0 = p0; generalize p 1 = p1; generalize q 0 = q0; generalize q 1 = q1
  rcases p1 with x | _ | β <;> rcases q1 with y | _ | γ <;> rcases p0 with x' | _ | β' <;>
    rcases q0 with y' | _ | γ' <;> simp [single_apply, hR]

omit [Fintype X] in
/-- The bond matrix between two registers.
Auxiliary to `module: static-chain.main`. -/
theorem chainBond_mid (R i : ℕ) (hi : i + 1 + 1 ≠ R) (p q) :
    chainBond R P Q τ (i + 1) p q = ∑ α : S ⊕ S,
      (Sum.elim (fun α ↦ -(single (.inr (some α)) (.inr none) 1))
        (fun α ↦ -(single (.inr none) (.inr (some α)) 1)) α :
          Matrix (ChainLetter X S) (ChainLetter X S) ℂ) (q 0) (p 0) *
      (Sum.elim (fun α ↦ single (.inr none) (.inr (some α)) 1)
        (fun α ↦ single (.inr (some α)) (.inr none) 1) α :
          Matrix (ChainLetter X S) (ChainLetter X S) ℂ) (q 1) (p 1) := by
  unfold chainBond
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply]
  generalize p 0 = p0; generalize p 1 = p1; generalize q 0 = q0; generalize q 1 = q1
  rcases p1 with x | _ | β <;> rcases q1 with y | _ | γ <;> rcases p0 with x' | _ | β' <;>
    rcases q0 with y' | _ | γ' <;> simp [single_apply, hi, eq_comm, apply_ite Neg.neg]

end Matrices

end CftAnyons
