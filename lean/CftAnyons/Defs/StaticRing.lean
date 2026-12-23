/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.DualPower
public import CftAnyons.Defs.GroupCode
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.StaticChain

/-!
# The static Hamiltonian on the punctured ring

A block with one map from the unit for every letter of the chain carries the matrices of the chain
as endomorphisms. The static Hamiltonian on the ring of `n` groups of `R` blocks is the sum of the
arc operators of these endomorphisms, with a penalty on the blocks without an allowed letter. It is
defined once for all punctures. No letter records a time or an order of operations.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap
open scoped DaggerCategory

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

variable {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

/-- The term on the block `i` of a group: the penalty `R ^ 36` on the states without a letter
allowed at `i`, the matrix `chainSite` at the weight `R ^ 32` with the coupling `R⁻¹⁶`, and the
constant `-e`. `db: static-ring-terms` -/
def staticSiteTerm {B : C} (R : ℕ) (b : ChainLetter X S → (𝟙_ C ⟶ B)) (P Q : S → Matrix X X ℂ)
    (e : ℝ) (i : ℕ) : tensorPow B 1 ⟶ tensorPow B 1 :=
  let used : B ⟶ B := ∑ l, if ChainLetter.allowed i l then (b l)† ≫ b l else 0
  let unused : tensorPow B 1 ⟶ tensorPow B 1 := 𝟙 _ - used ▷ 𝟙_ C
  ((R : ℂ) ^ 36) • unused +
    ((R : ℂ) ^ 32) • wordGate b 1 (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i) - (e : ℂ) • 𝟙 _

/-- The term on the blocks `i` and `i + 1`: the matrix `chainBond` at the weight `R ^ 32` with the
coupling `R⁻¹⁶`. `db: static-ring-terms` -/
def staticBondTerm {B : C} (R : ℕ) (b : ChainLetter X S → (𝟙_ C ⟶ B)) (P Q : S → Matrix X X ℂ)
    (i : ℕ) : tensorPow B 2 ⟶ tensorPow B 2 :=
  ((R : ℂ) ^ 32) • wordGate b 2 (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)

/-- The static Hamiltonian of the matrices `P` and `Q` on the ring of `n * R` blocks round the
puncture `z`: the sum over all blocks `j` of the arc operators of the term on the block `j` and the
term on the blocks `j` and `j + 1`. The terms depend only on `j` modulo `R`.
`db: static-ring-hamiltonian` -/
def staticHamiltonian (z : Center C) (a' B B' : C) [ExactPairing z.1 a'] [ExactPairing B B']
    {n R : ℕ} (h : 2 ≤ n * R) (b : ChainLetter X S → (𝟙_ C ⟶ B)) (P Q : S → Matrix X X ℂ)
    (e : ℝ) : RingSpace z a' B (n * R) →L[ℂ] RingSpace z a' B (n * R) :=
  ∑ j : Fin (n * R),
    (ringOp a' (arcOp z B B' (show 1 + (n * R - 1) = n * R by omega) (j : ℤ)
        (staticSiteTerm R b P Q e (j.val % R))) +
      ringOp a' (arcOp z B B' (show 2 + (n * R - 2) = n * R by omega) (j : ℤ)
        (staticBondTerm R b P Q (j.val % R))))

/-- `S` is a static Hamiltonian of the energy `K` on the ring of `M = n R m` sites: for some
Hermitian matrices `P` and `Q` whose cyclic pair energy is the ring of links for `K` at the
parameter `τ`, and some constant `e`, it is at every puncture the static Hamiltonian of `P`, `Q` and
`e` after the regrouping of blocks. `db: static-site-hamiltonian` -/
def IsStaticHamiltonian (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M : ℕ} [NeZero n]
    [NeZero d] (h : 2 ≤ n * R) (e : n * R * m = M)
    (b : ChainLetter (LinkLetter n d) (LinkLetter n d × LinkLetter n d) → (𝟙_ C ⟶ tensorPow Y m))
    (K : SpinWords n d →L[ℂ] SpinWords n d) (τ : ℝ) (S : StageAlgebra C Y M) : Prop :=
  letI := tensorPowExactPairing Y Y' m
  ∃ (P Q : LinkLetter n d × LinkLetter n d → Matrix (LinkLetter n d) (LinkLetter n d) ℂ) (c : ℝ),
    (∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) ∧ pairEnergy n P Q = linkRing K τ ∧
    ∀ p : Puncture C,
      block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p ∘L
        siteRegroup p.obj.obj p.dual Y m (n * R) e =
      siteRegroup p.obj.obj p.dual Y m (n * R) e ∘L
        staticHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) h b P Q c

/-- The product code: a spin word goes to one word of unit copies, the spin with an empty link
register on the first block of every group and an empty register on every other block. Every group
is encoded on its own. `db: static-code` -/
def staticCode {Y : C} {n R m d : ℕ} [NeZero n] [NeZero d] {S : Type*}
    (b : ChainLetter (LinkLetter n d) S → (𝟙_ C ⟶ tensorPow Y m)) :
    SpinWords n d →L[ℂ] NeutralRing C Y (n * (R * m)) :=
  groupCode (Λ := Unit) (fun p ↦ unitWord b R (fun i ↦
    if i.val = 0 then .inl (p.1, 0) else .inr none) ≫ (blockPowerIso Y m R).hom) fun _ ↦ 1

end CategoryTheory.Center
