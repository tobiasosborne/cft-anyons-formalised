/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CentreProbe
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.SectorLetter

/-!
# The test of a puncture by a list of trials

At a puncture `z` a trial sends out its probe on one side of the mark, carries it round the puncture
and takes it back on the other side. It accepts a morphism from `z` to its mark on which both ways
agree. This file has the two maps, the two hypotheses on the trials that the limits of the ring
Hamiltonian use, and the trials of a list of punctures with a common probe.

## Main definitions

* `CategoryTheory.TrialObjects.start`, `CategoryTheory.TrialObjects.back`: the start and the return
  map of a trial.
* `CategoryTheory.TrialObjects.HasGap`: the trials test the puncture with a constant.
* `CategoryTheory.TrialObjects.Selects`: exactly one trial accepts the puncture, on a line.
* `CategoryTheory.Center.probeTrials`: the trials of a list of punctures with a common probe.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

namespace TrialObjects

variable {Q : Type*} (T : TrialObjects C Q)

/-- The start map `i_q f = K⁺_q f` on the morphisms from the puncture to the mark.
`db: trial-start` -/
def start (z : Center C) (q : Q) : (z.1 ⟶ T.mark q) →ₗ[ℂ] (z.1 ⟶ T.swept q ⊗ T.probe q) :=
  Linear.rightComp ℂ z.1 (T.after q)

/-- The return map `j_q g = L (K⁻_q g)`, `L` the bend map of the puncture `z`, which carries the
probe round the puncture to the other side of the mark. `db: trial-back` -/
def back (z : Center C) (c' : Q → C) [∀ q, ExactPairing (T.probe q) (c' q)] (q : Q) :
    (z.1 ⟶ T.mark q) →ₗ[ℂ] (z.1 ⟶ T.swept q ⊗ T.probe q) :=
  Center.bend ℂ z (T.probe q) (c' q) (T.swept q) ∘ₗ Linear.rightComp ℂ z.1 (T.before q)

/-- The trials test the puncture `z` with the constant `σ`: every pair `(f, g)` is as close to a
pair with `i f' = j g'` as the difference `i f - j g` says. The solutions may form a space of any
dimension. This is `hi` of `selector-assembly.heat`. `db: trial-gap` -/
def HasGap (z : Center C) (a' : C) [ExactPairing z.1 a'] (c' : Q → C)
    [∀ q, ExactPairing (T.probe q) (c' q)] (σ : ℝ) : Prop :=
  ∀ q (f g : z.1 ⟶ T.mark q), ∃ f' g', T.start z q f' = T.back z c' q g' ∧
    σ ^ 2 * ((traceForm a' (f - f') (f - f')).re + (traceForm a' (g - g') (g - g')).re) ≤
      (traceForm a' (T.start z q f - T.back z c' q g) (T.start z q f - T.back z c' q g)).re

/-- At the puncture `z` the trial `q₀` has the line of `f₀` as its solutions, and no other trial has
a solution. These are `hz` and `hq` of `selector-assembly.heat`. `db: trial-selects` -/
structure Selects (z : Center C) (a' : C) [ExactPairing z.1 a'] (c' : Q → C)
    [∀ q, ExactPairing (T.probe q) (c' q)] (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) : Prop where
  norm : traceForm a' f₀ f₀ = 1
  solution : ∃ g₀, T.back z c' q₀ g₀ = T.start z q₀ f₀
  line : ∀ f g, T.start z q₀ f = T.back z c' q₀ g → ∃ t : ℂ, f = t • f₀
  empty : ∀ q, q ≠ q₀ → ∀ f g, T.start z q f = T.back z c' q g → f = 0

end TrialObjects

namespace Center

/-- The trials of a list of punctures with a common probe: `mark s` is the underlying object of
`ζ s`, `swept s = mark s ⊗ c'` and `probe s = c`. The half-braiding of `ζ s` enters in `before`. The
two isometry fields are the output `cup_isometry` of `centre-averaging`. The phase of the trial `s`
in the Hamiltonian is fixed by the `inverseTwist` of `ζ s`. That it is the inverse of the ribbon
twist is not proved. `db: probe-trials` -/
def probeTrials {ι : Type*} (ζ : ι → Puncture C) (c c' : C) [ExactPairing c c'] (κ : c ⟶ c)
    (h : ∀ s, probeAfter (ζ s).obj.obj c c' κ ≫ (probeAfter (ζ s).obj.obj c c' κ)† = 𝟙 _ ∧
      probeBefore (ζ s).obj.obj c c' κ ≫ (probeBefore (ζ s).obj.obj c c' κ)† = 𝟙 _) :
    TrialObjects C ι where
  mark s := (ζ s).obj.obj.1
  swept s := (ζ s).obj.obj.1 ⊗ c'
  probe _ := c
  after s := probeAfter (ζ s).obj.obj c c' κ
  before s := probeBefore (ζ s).obj.obj c c' κ
  after_isometry s := (h s).1
  before_isometry s := (h s).2

/-- The probe of every trial has the pairing of `c`. `db: probe-trials` -/
instance {ι : Type*} (ζ : ι → Puncture C) (c c' : C) [ExactPairing c c'] (κ : c ⟶ c)
    (h : ∀ s, probeAfter (ζ s).obj.obj c c' κ ≫ (probeAfter (ζ s).obj.obj c c' κ)† = 𝟙 _ ∧
      probeBefore (ζ s).obj.obj c c' κ ≫ (probeBefore (ζ s).obj.obj c c' κ)† = 𝟙 _) (s : ι) :
    ExactPairing ((probeTrials ζ c c' κ h).probe s) c' := inferInstanceAs (ExactPairing c c')

end Center

end CategoryTheory
