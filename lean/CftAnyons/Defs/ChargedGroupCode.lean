/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.MarkWord
public import CftAnyons.Defs.NaturalFamily

/-!
# The group code with one charged mark

The comparison map of a sector. Every group of a ring carries a spin letter, and one group carries
in addition a mark, a letter with values in the object of a puncture. The position of the mark runs
through the ring in a wave.

## Main definitions

* `CategoryTheory.markObj`, `CategoryTheory.chargedCopies`: the letters of a group.
* `CategoryTheory.Center.chargedCode`: the code of the spin words, with the wave of the mark.
* `CategoryTheory.Center.markPhase`, `CategoryTheory.Center.Puncture.unitVector`: the phase of one
  step of the mark and the normalised identity of a puncture.
* `CategoryTheory.Center.chargedSiteCode`: the code on the ring of sites at a listed puncture.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

namespace CategoryTheory

/-- The object of a letter: the unit for a letter without a mark, `b s` for a letter with the mark
`s`. `db: mark-object` -/
def markObj {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type*} (b : ι → C) :
    Option ι → C
  | none => 𝟙_ C
  | some s => b s

/-- The letters of a group of `R` blocks: the spin letter `a` sits at the block `0`, the other
blocks are blank, and the mark `s`, if there is one, sits at the block `i`.
`db: charged-group-letters` -/
def chargedCopies {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type*} {b : ι → C} {B : C}
    {d R : ℕ} (e : ∀ x : Option (Fin d) × Option ι, markObj b x.2 ⟶ B) :
    ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow B R
  | (a, none) => unitWord (fun o ↦ e (o, none)) R fun i ↦ if i.val = 0 then some a else none
  | (a, some (s, i)) => markWord (e (if i.val = 0 then some a else none, some s))
      (fun o ↦ e (o, none)) R i fun l ↦ if l.val = 0 then some a else none

namespace Center

/-- The code of the spin words on the ring at `z` with one mark `s` in the wave of the phase `p`:
the word `w` goes to `(n R)^(-1/2) ∑ p ^ (a R + i)` times `f` followed by the word with the marked
letter `(w a, s, i)` in the group `a`, read on the ring of `n * t` sites.
`db: charged-group-code` -/
def chargedCode {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {b : ι → C} (z : Center C) (a' : C) [ExactPairing z.1 a'] {Y : C}
    {t n d R : ℕ} [NeZero n]
    (g : ∀ x : Fin d × Option (ι × Fin R), markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow Y t)
    (s : ι) (f : z.1 ⟶ b s) (p : ℂ) : SpinWords n d →L[ℂ] RingSpace z a' Y (n * t) :=
  LinearMap.toContinuousLinearMap (F' := RingSpace z a' Y (n * t))
    ((EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.constr ℂ fun w ↦
      ((((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) • ∑ a : Fin n, ∑ i : Fin R, p ^ (a.val * R + i.val) •
        (f ≫ markWord (g (w (ZMod.finEquiv n a), some (s, i))) (fun x ↦ g (x, none)) n a
          (w ∘ ZMod.finEquiv n) ≫ (blockPowerIso Y t n).hom : z.1 ⟶ tensorPow Y (n * t)) :
        RingSpace z a' Y (n * t)))

/-- The phase of one step of the mark on a ring of `N` blocks, `e^{-2πi spin / N}`.
`db: mark-phase` -/
def markPhase (spin : ℝ) (N : ℕ) : ℂ := Complex.exp (-(2 * Real.pi * (spin / N)) * Complex.I)

/-- The identity of the object of a puncture, divided by its norm. `db: puncture-unit-vector` -/
def Puncture.unitVector {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (p : Puncture C) :
    p.obj.obj.1 ⟶ p.obj.obj.1 :=
  (((Real.sqrt (traceForm p.dual (𝟙 p.obj.obj.1) (𝟙 p.obj.obj.1)).re)⁻¹ : ℝ) : ℂ) • 𝟙 _

/-- The code on the ring of `n * (R * m)` sites at the puncture `ζ s`, with the letters of the idle
blocks `e` and the phase of the spin of `s`. `db: charged-site-code` -/
def chargedSiteCode {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} (ζ : ι → Puncture C) (spin : ι → ℝ) {Y : C} {n R m d : ℕ} [NeZero n]
    (e : ∀ x : Option (Fin d) × Option ι, markObj (fun s ↦ (ζ s).obj.obj.1) x.2 ⟶ tensorPow Y m)
    (s : ι) : SpinWords n d →L[ℂ] RingSpace (ζ s).obj.obj (ζ s).dual Y (n * (R * m)) :=
  chargedCode (b := fun s ↦ (ζ s).obj.obj.1) (ζ s).obj.obj (ζ s).dual
    (fun x ↦ chargedCopies (R := R) e x ≫ (blockPowerIso Y m R).hom) s (ζ s).unitVector
      (markPhase (spin s) (n * R))

end Center

end CategoryTheory
