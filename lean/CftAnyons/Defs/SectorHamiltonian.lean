/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcOperator
public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.Dagger.Dual
public import CftAnyons.Defs.DualPower
public import CftAnyons.Defs.MarkWord
public import CftAnyons.Defs.PunctureProjection
public import CftAnyons.Defs.RingSpace
public import CftAnyons.Defs.SectorGate
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.StageAlgebra

/-!
# The ring Hamiltonian with charged letters

The ring of `N = n R` cells `X` round a puncture `z` has one Hamiltonian, the sum of the arc
operators of a term on one cell and a term on two cells. The data are a finite list of trials with
their objects and isometries (`TrialObjects`), a letter in `X` for every decorated clock letter, one
phase and one energy on the data words for every trial. The Hamiltonian is defined at every puncture
by the same terms.

The idle comparison sends a spin word to the wave of the idle words that carry it, with the momentum
given by the phase of the trial. On a ring of sites the Hamiltonian is one element of the stage
algebra, characterised by its blocks at all punctures.

## Main definitions

* `CategoryTheory.Center.sectorHamiltonian`: the ring Hamiltonian with charged letters.
* `CategoryTheory.Center.sectorComparison`: the idle comparison of a trial.
* `CategoryTheory.Center.IsSectorSiteHamiltonian`: the Hamiltonian as an element of the stage
  algebra.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing ContinuousLinearMap CftAnyons CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]

/-- The ring Hamiltonian with charged letters at the puncture `z`: the sum over the cells `j` of the
term on the cell `j` and the term on the cells `j, j + 1`. The last bond is the seam. The terms do
not depend on `z`; the half-braidings of the listed punctures enter them only through the isometries
`before q`. The final head carries the whole matrix of `K q`, so the energies are put in and not
derived from the category. `db: sector-hamiltonian` -/
def sectorHamiltonian [DecidableEq V] (z : Center C) (a' X X' : C) [ExactPairing z.1 a']
    [ExactPairing X X'] (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (h : 2 ≤ n * R)
    (p : Q → ℂ)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    RingSpace z a' X (n * R) →L[ℂ] RingSpace z a' X (n * R) :=
  ∑ j : Fin (n * R),
    (ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) (j : ℤ)
        (sectorCellTerm v h K j)) +
      ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℤ)
        (sectorBondTerm v p)))

/-- The idle comparison of the trial `q` at the puncture `z`, for a morphism `f` from the puncture
to the mark. A spin word `w` goes to the wave `N^{-1/2} ∑_j p_q^j` of the idle words with the mark
at the cell `j` and the data of `w` at the offset `0`. For a listed puncture the phase is chosen
so that `p_q ^ N` is its `inverseTwist`. That this scalar is the inverse of the ribbon twist is not
proved.
`db: sector-idle-comparison` -/
def sectorComparison {d : ℕ} [NeZero n] (z : Center C) (a' X : C) [ExactPairing z.1 a']
    (v : ∀ p : SectorLetter Q n R (Fin d), T.obj p.1 ⟶ X) (hR : 0 < R) (p : Q → ℂ) (q : Q)
    (f : z.1 ⟶ T.mark q) : SpinWords n d →L[ℂ] RingSpace z a' X (n * R) :=
  ∑ w : ZMod n → Fin d,
    let x (i : Fin (n * R)) : Payload n R (Fin d) (.R : ClockLetter Unit (n * R)) :=
      ⟨fun _ ↦ sparseWord ⟨0, hR⟩ (w ∘ ZMod.finEquiv n) i, trivial⟩
    let y (i : Fin (n * R)) : Payload n R (Fin d) (.B0 () : ClockLetter Unit (n * R)) :=
      ⟨fun _ ↦ sparseWord ⟨0, hR⟩ (w ∘ ZMod.finEquiv n) i, trivial⟩
    let vec : RingSpace z a' X (n * R) :=
      ∑ j : Fin (n * R), p q ^ (j : ℕ) •
        (f ≫ markWord (v ⟨.B0 q, y j⟩) (fun i ↦ v ⟨.R, x i⟩) (n * R) j id)
    toSpanSingleton ℂ (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) • vec) ∘L
      innerSL ℂ (EuclideanSpace.single w (1 : ℂ) : SpinWords n d)

/-- `S` is the Hamiltonian with charged letters on the ring of `M = n R m` sites: at every puncture
`P` its block is `sectorHamiltonian` on the ring of `n R` blocks of `m` sites, after the regrouping.
`db: sector-site-hamiltonian` -/
def IsSectorSiteHamiltonian (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {Q : Type*} [Fintype Q]
    {T : TrialObjects C Q} {n R m d M : ℕ} [NeZero n] (hR : 0 < R) (h : 2 ≤ n * R)
    (e : n * R * m = M)
    (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ tensorPow Y m) (p : Q → ℂ)
    (K : Q → SpinWords n d →L[ℂ] SpinWords n d) (S : StageAlgebra C Y M) : Prop :=
  letI := tensorPowExactPairing Y Y' m
  ∀ P : Puncture C,
    stagePunctureProjection P Y M S ∘L siteRegroup P.obj.obj P.dual Y m (n * R) e =
      siteRegroup P.obj.obj P.dual Y m (n * R) e ∘L
        sectorHamiltonian P.obj.obj P.dual (tensorPow Y m) (dualPow Y' m) v h p
          (fun q ↦ programOnData hR (K q))

end CategoryTheory.Center
