/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.ExponentialMap
public import CftAnyons.ForMathlib.LpIndicatorCLM
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The ultralocal net

The ultralocal net is an example for the hypotheses on nets on an infinite-dimensional space. Its
space is the symmetric Fock space of `L²(ℝ/ℤ)`, given by an exponential map, and the algebra of an
arc consists of all operators on the Fock space of the functions supported in the arc, acting on the
first factor of the space. The local degrees of freedom are not coupled. It is not a conformal field
theory: the arc algebras are of type I, and the generator of the rotations has both signs.
-/

@[expose] public section

open MeasureTheory Set

namespace CftAnyons

/-- The square integrable functions of the turn. `db: turn-space` -/
noncomputable abbrev TurnL2 := Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))

/-- The turns whose point lies in a proper arc form a measurable set. `db: arc-projection` -/
theorem ProperArc.measurableSet_turns (I : ProperArc) :
    MeasurableSet {t : AddCircle (1 : ℝ) |
      circleTurnPoint_periodic.lift t ∈ (I : Set (OnePoint ℝ))} := by
  have h : Continuous (circleTurnPoint_periodic.lift : AddCircle (1 : ℝ) → OnePoint ℝ) :=
    continuous_circleTurnPoint.quotient_lift _
  exact (I.isOpen.preimage h).measurableSet

/-- Restriction of a square integrable function of the turn to a proper arc.
`db: arc-projection` -/
noncomputable def arcProjection (I : ProperArc) : TurnL2 →L[ℂ] TurnL2 :=
  Lp.indicatorCLM ℂ I.measurableSet_turns

/-- The unitaries `u x` translate functions of the turn: `(u x f) t = f (t - x)`.
`db: turn-translation` -/
def IsTurnTranslation (u : ℝ → unitary (TurnL2 →L[ℂ] TurnL2)) : Prop :=
  ∀ (x : ℝ) (f : TurnL2), ((u x : TurnL2 →L[ℂ] TurnL2) f : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume]
    fun t ↦ f (t - (x : AddCircle (1 : ℝ)))

/-- `A` is the ultralocal net of the exponential map `e`: the algebra of an arc is the exponential
algebra of the projection of the arc, and the vacuum is the exponential vector of `0`.
`db: ultralocal-net` -/
structure IsUltralocalNet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (e : TurnL2 → H) (A : CircleNet H) : Prop where
  /-- The map is exponential. -/
  isExponential : IsExponential e
  /-- The algebra of an arc. -/
  algebras_eq : ∀ I, A.algebras I = expAlgebra e (arcProjection I)
  /-- The vacuum is the exponential vector of `0`. -/
  vacuum_eq : A.vacuum = e 0

end CftAnyons
