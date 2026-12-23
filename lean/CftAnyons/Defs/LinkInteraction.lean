/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Static link variables

Every edge of a finite graph carries a register, and every vertex a spin with `d` letters. The term
at a vertex moves its spin by a Weyl operator and records the move with opposite signs on the edges
that leave and enter it. In the first order in which the registers can return with a nonscalar
action every vertex has moved once, and the coefficients are chosen such that this action is a
supplied operator `K` on all spins. No register records an order of moves.

On a ring the registers are read in rotated coordinates, so that all vertices have the same term if
`K` is invariant under the shift.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

noncomputable section

/-- The labels of a register: one Weyl index for every vertex, and a sign modulo three.
`db: link-label` -/
abbrev LinkLabel (V : Type*) (d : ℕ) := (V → Fin d × Fin d) × ZMod 3

/-- The phase of the Weyl operator with index `h` at the letter `x`. `db: weyl-phase` -/
def weylPhase {d : ℕ} (h : Fin d × Fin d) (x : Fin d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h.2 : ℕ) * (x : ℕ) / d)

/-- The bounded operator on a finite word space that sends the basis vector of `x` to `c x` times
the basis vector of `f x`.
`db: monomial-operator` -/
def monomialOp {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι) (c : ι → ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun ι ℂ).toBasis.constr ℂ fun x ↦
    c x • EuclideanSpace.single (f x) (1 : ℂ))

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {d : ℕ}

/-- The Weyl operator of a word of indices: every letter `x v` is shifted by `(h v).1` with the
phase of `(h v).2`. `db: weyl-word` -/
def weylWord (h : V → Fin d × Fin d) :
    EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d) :=
  monomialOp (fun x v ↦ x v + (h v).1) fun x ↦ ∏ v, weylPhase (h v) (x v)

/-- The coefficient of `K` at a Weyl word, `Tr (W(h)† K) / dim`. `db: weyl-coefficient` -/
def weylCoeff (K : EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d))
    (h : V → Fin d × Fin d) : ℂ :=
  LinearMap.trace ℂ _ (adjoint (weylWord h) ∘L K).toLinearMap / (d : ℂ) ^ Fintype.card V

/-- The number of edges between a set of vertices and its complement, for the graph with the edges
`e` from `s e` to `t e`. `db: cut-size` -/
def cutSize (s t : E → V) (S : Finset V) : ℕ :=
  (Finset.univ.filter fun e ↦ ¬(s e ∈ S ↔ t e ∈ S)).card

/-- The cut coefficient of a graph: the sum over all orders of the vertices of the product, over the
proper nonempty initial sets, of the inverse cut sizes. `db: cut-coefficient` -/
def cutCoefficient (s t : E → V) : ℝ :=
  ∑ π : Fin (Fintype.card V) ≃ V, ∏ i : Fin (Fintype.card V),
    if i.val = 0 then 1 else
      ((cutSize s t (Finset.univ.filter fun v ↦ (π.symm v).val < i.val) : ℝ))⁻¹

/-- The coefficient of the vertex terms: the principal `n`th root of `(-1)^(n-1) k / (2 c)`, for `n`
vertices, the Weyl coefficient `k` and the cut coefficient `c`. `db: link-root` -/
def linkRoot (n : ℕ) (c : ℝ) (k : ℂ) : ℂ :=
  ((-1) ^ (n - 1) * k / (2 * c)) ^ ((n : ℂ)⁻¹)

/-- The states of the spins and registers of a graph. `db: link-space` -/
abbrev LinkSpace (V E : Type*) [Fintype V] [Fintype E] (d : ℕ) :=
  EuclideanSpace ℂ ((V → Fin d) × (E → LinkLabel V d))

/-- The move at the vertex `v` with the index word `h`: the Weyl operator of `h v` on the spin at
`v`, and the label `(h, 1)` added on the edges that leave `v` and subtracted on those that enter it.
`db: link-move` -/
def linkMove (s t : E → V) (v : V) (h : V → Fin d × Fin d) :
    LinkSpace V E d →L[ℂ] LinkSpace V E d :=
  monomialOp (fun x ↦ (Function.update x.1 v (x.1 v + (h v).1), fun e ↦
      let b := if s e = v then x.2 e + (h, 1) else x.2 e
      if t e = v then b - (h, 1) else b))
    fun x ↦ weylPhase (h v) (x.1 v)

/-- The interaction of spins and registers: the sum over all vertices and all index words of the
moves with their coefficients, and the adjoints. `db: link-interaction` -/
def linkInteraction (s t : E → V)
    (K : EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d)) :
    LinkSpace V E d →L[ℂ] LinkSpace V E d :=
  ∑ v, ∑ h : V → Fin d × Fin d,
    let a := linkRoot (Fintype.card V) (cutCoefficient s t) (weylCoeff K h)
    a • linkMove s t v h + (starRingEnd ℂ a) • adjoint (linkMove s t v h)

/-- The number of registers that are not in the state zero. `db: link-cost` -/
def linkCost (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (d : ℕ)
    [NeZero d] : LinkSpace V E d →L[ℂ] LinkSpace V E d :=
  monomialOp id fun x ↦ ((Finset.univ.filter fun e ↦ x.2 e ≠ 0).card : ℂ)

/-- The insertion of the zero labels. `db: link-insertion` -/
def linkInsert (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (d : ℕ)
    [NeZero d] : EuclideanSpace ℂ (V → Fin d) →L[ℂ] LinkSpace V E d :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (V → Fin d) ℂ).toBasis.constr ℂ
    fun x ↦ EuclideanSpace.single (x, 0) 1)

/-! ### The ring -/

/-- The letters of a site of the ring of links: a spin and the register of the outgoing edge.
`db: link-letter` -/
abbrev LinkLetter (n d : ℕ) := Fin d × LinkLabel (ZMod n) d

instance {n d : ℕ} [NeZero n] : Fintype (LinkLetter n d) := inferInstance

instance {n d : ℕ} [NeZero n] : DecidableEq (LinkLetter n d) := inferInstance

/-- The move at the site `j` of the ring in rotated coordinates: the Weyl operator of `b 0` on the
spin, the label `(b, 1)` added to the outgoing register, and `(b (· - 1), 1)` subtracted from the
incoming one. `db: link-ring-move` -/
def linkRingMove (n d : ℕ) [NeZero n] (j : ZMod n) (b : ZMod n → Fin d × Fin d) :
    EuclideanSpace ℂ (ZMod n → LinkLetter n d) →L[ℂ]
      EuclideanSpace ℂ (ZMod n → LinkLetter n d) :=
  monomialOp (fun x ↦
      let y := Function.update x j ((x j).1 + (b 0).1, (x j).2 + (b, 1))
      Function.update y (j - 1) ((y (j - 1)).1, (y (j - 1)).2 - (fun i ↦ b (i - 1), 1)))
    fun x ↦ weylPhase (b 0) (x j).1

/-- The Hamiltonian of links on the ring of `n` spins for the energy `K` at the parameter `τ`,
without subtracting the ground energy: `τ^(-n)` times the number of occupied registers plus `τ`
times the interaction.
`db: link-ring` -/
def linkRing {n d : ℕ} [NeZero n] [NeZero d] (K : SpinWords n d →L[ℂ] SpinWords n d) (τ : ℝ) :
    EuclideanSpace ℂ (ZMod n → LinkLetter n d) →L[ℂ]
      EuclideanSpace ℂ (ZMod n → LinkLetter n d) :=
  ((τ⁻¹ ^ n : ℝ) : ℂ) • (monomialOp id
      (fun x ↦ ((Finset.univ.filter fun j ↦ (x j).2 ≠ 0).card : ℂ)) +
    (τ : ℂ) • ∑ j, ∑ b : ZMod n → Fin d × Fin d,
      let a := linkRoot n (cutCoefficient (fun i : ZMod n ↦ i) fun i ↦ i + 1) (weylCoeff K b)
      a • linkRingMove n d j b + (starRingEnd ℂ a) • adjoint (linkRingMove n d j b))

/-- The insertion of the zero labels on the ring. `db: link-ring-insertion` -/
def linkRingInsert (n d : ℕ) [NeZero n] [NeZero d] :
    SpinWords n d →L[ℂ] EuclideanSpace ℂ (ZMod n → LinkLetter n d) :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.constr ℂ
    fun x ↦ EuclideanSpace.single (fun j ↦ (x j, 0)) 1)

end

end CftAnyons
