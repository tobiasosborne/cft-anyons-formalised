/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LinkInteraction
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# A chain of empty sites between neighbouring spins

A nearest-neighbour energy on a ring of `n` spins with letters `X` is written as a sum of products
`A α ⊗ B α`. Between two neighbouring spins there are `R - 1` registers with the states empty or one
excitation of a type `α`. The excitations hop with the Dirichlet Laplacian and are created next to
the spins. The matrices here act on words of one and two sites. The first index is the input.
-/

@[expose] public section

namespace CftAnyons

noncomputable section

/-- The operator on words of length `n` that acts on the letter `j` by the matrix `A` and on the
letter `j + 1` by `B`. `db: pair-placement` -/
def pairAt {n : ℕ} [NeZero n] {X : Type*} [Fintype X] [DecidableEq X] (A B : Matrix X X ℂ)
    (j : ZMod n) : EuclideanSpace ℂ (ZMod n → X) →L[ℂ] EuclideanSpace ℂ (ZMod n → X) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) fun x y ↦
    if ∀ i, i ≠ j → i ≠ j + 1 → x i = y i then A (x j) (y j) * B (x (j + 1)) (y (j + 1)) else 0

/-- The cyclic nearest-neighbour energy `∑ j, ∑ α, A α at j times B α at j + 1`.
`db: cyclic-pair-energy` -/
def pairEnergy (n : ℕ) [NeZero n] {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S]
    (A B : S → Matrix X X ℂ) :
    EuclideanSpace ℂ (ZMod n → X) →L[ℂ] EuclideanSpace ℂ (ZMod n → X) :=
  ∑ j, ∑ α, pairAt (A α) (B α) j

/-- The letters of the chain: a letter of a spin, or a register that is empty or carries an
excitation. `db: chain-letter` -/
abbrev ChainLetter (X S : Type*) := X ⊕ Option S

variable {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

/-- The letters allowed at the site `i` of a group: spins at `0`, registers at the others.
`db: allowed-chain-letter` -/
def ChainLetter.allowed (i : ℕ) : ChainLetter X S → Bool
  | .inl _ => i = 0
  | .inr _ => i ≠ 0

/-- The matrix of the terms on the site `i` of a group, at the coupling `τ`: on a spin
`τ² (R - 1) / 2` times the sum of the squares of the coupled matrices, and the energy `2` of an
excitation on a register. `db: chain-site-matrix` -/
def chainSite (R : ℕ) (A B : S → Matrix X X ℂ) (τ : ℝ) (i : ℕ) :
    Matrix (Fin 1 → ChainLetter X S) (Fin 1 → ChainLetter X S) ℂ := fun p q ↦
  match p 0, q 0 with
  | .inl x, .inl y => if i = 0 then
      ((τ ^ 2 * ((R : ℝ) - 1) / 2 : ℝ) : ℂ) * ∑ α, (A α * A α + B α * B α) y x else 0
  | .inr (some α), .inr (some β) => if i ≠ 0 ∧ α = β then 2 else 0
  | _, _ => 0

/-- The matrix of the terms on the sites `i` and `i + 1`: at `i = 0` the coupling
`τ √(R/2) A α` of the spin to the creation and annihilation of the type `α` on its right, at
`i = R - 1` the coupling `-τ √(R/2) B α` to the last register, and hopping with amplitude `-1`
between. `db: chain-bond-matrix` -/
def chainBond (R : ℕ) (A B : S → Matrix X X ℂ) (τ : ℝ) (i : ℕ) :
    Matrix (Fin 2 → ChainLetter X S) (Fin 2 → ChainLetter X S) ℂ := fun p q ↦
  let g : ℂ := ((τ * Real.sqrt (R / 2) : ℝ) : ℂ)
  match p 0, p 1, q 0, q 1 with
  | .inl x, .inr none, .inl y, .inr (some α) => if i = 0 then g * A α y x else 0
  | .inl x, .inr (some α), .inl y, .inr none => if i = 0 then g * A α y x else 0
  | .inr none, .inl x, .inr (some α), .inl y => if i + 1 = R then -g * B α y x else 0
  | .inr (some α), .inl x, .inr none, .inl y => if i + 1 = R then -g * B α y x else 0
  | .inr none, .inr (some α), .inr (some β), .inr none =>
      if i ≠ 0 ∧ i + 1 ≠ R ∧ α = β then -1 else 0
  | .inr (some α), .inr none, .inr none, .inr (some β) =>
      if i ≠ 0 ∧ i + 1 ≠ R ∧ α = β then -1 else 0
  | _, _, _, _ => 0

/-- The words of `N` letters of the chain.
`db: chain-word-space` -/
abbrev ChainWords (N : ℕ) (X S : Type*) [Fintype X] [Fintype S] :=
  EuclideanSpace ℂ (ZMod N → ChainLetter X S)

/-- The operator on words of length `N` given by a matrix on the `k` letters from `j`, its first
index the input. `db: chain-placement` -/
def chainAt {N : ℕ} [NeZero N] (k : ℕ)
    (t : Matrix (Fin k → ChainLetter X S) (Fin k → ChainLetter X S) ℂ) (j : ZMod N) :
    ChainWords N X S →L[ℂ] ChainWords N X S :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) fun y x ↦
    if ∀ i, (∀ a : Fin k, i ≠ j + (a.val : ZMod N)) → y i = x i then
      t (fun a ↦ x (j + (a.val : ZMod N))) (fun a ↦ y (j + (a.val : ZMod N))) else 0

/-- The chain Hamiltonian on words of `n * R` letters, without subtracting the ground energy:
`τ⁻²` times all site and bond terms, with the coupling `τ = R⁻¹⁶`, and the cost `R ^ 36` for every
letter that is not allowed at its site. `db: chain-hamiltonian` -/
def chainHamiltonian (n R : ℕ) [NeZero (n * R)] (A B : S → Matrix X X ℂ) :
    ChainWords (n * R) X S →L[ℂ] ChainWords (n * R) X S :=
  let τ : ℝ := ((R : ℝ) ^ 16)⁻¹
  ((R : ℝ) ^ 32 : ℂ) • ∑ j : Fin (n * R),
    (chainAt 1 (chainSite R A B τ (j.val % R)) (j.val : ZMod (n * R)) +
      chainAt 2 (chainBond R A B τ (j.val % R)) (j.val : ZMod (n * R))) +
  ((R : ℝ) ^ 36 : ℂ) • monomialOp id fun x ↦
    ((Finset.univ.filter fun j : ZMod (n * R) ↦ ¬(x j).allowed (j.val % R)).card : ℂ)

/-- The insertion of empty registers between the spins. `db: chain-insertion` -/
def chainInsert (n R : ℕ) (X S : Type*) [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    [NeZero n] [NeZero (n * R)] :
    EuclideanSpace ℂ (ZMod n → X) →L[ℂ] ChainWords (n * R) X S :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (ZMod n → X) ℂ).toBasis.constr ℂ
    fun x ↦ EuclideanSpace.single (fun j ↦ if j.val % R = 0 then .inl (x ((j.val / R : ℕ) : ZMod n))
      else .inr none) 1)

end

end CftAnyons
