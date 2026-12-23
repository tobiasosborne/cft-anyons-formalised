/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.Virasoro
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The central charge of a diffeomorphism covariant net

A diffeomorphism covariant local Möbius net has a projective representation `U` of the
diffeomorphisms of the circle that extends its Möbius representation. The net has the central charge
`c` if the infinitesimal action of such a `U` on the vectors of finite energy is given by operators
`L n` with the Virasoro relations for `c`: along every smooth curve of diffeomorphisms through the
identity with the velocity `f`, and after multiplication of the unitaries by phases, the derivative
is `i T(f)` with `T(f) = 2 π ∑ₙ f̂(n) L n`. Circle and velocity are measured in turns, so the
velocity `1` belongs to the rotation by `2 π t` and `T(1) = 2 π L 0`.

The phases are free, so `T(f)` is fixed only up to an additive real constant. The Virasoro relations
fix these constants.

`U` extends the Möbius representation of the net, and this cannot be dropped: for the net of the
current `J` of central charge one the operators `L n + i λ n J n + δₙ₀ λ² / 2` satisfy the
Virasoro relations with `1 + 12 λ²`. They act on the same algebras, but for `λ ≠ 0` they do not
give back the Möbius representation. So the central charge belongs to the net together with its
Möbius representation, not to the local algebras alone.

## Main definitions

* `CftAnyons.LocalMobiusNet.finiteEnergySpace`: the span of the weight spaces of the rotations.
* `CftAnyons.LocalMobiusNet.IsDiffeomorphismExtension`: `U` extends the Möbius representation to
  the diffeomorphisms.
* `CftAnyons.LocalMobiusNet.IsInfinitesimalAction`: the operators `L n` give the derivatives of `U`.
* `CftAnyons.LocalMobiusNet.HasCentralCharge`: the net has the central charge `c`.
-/

@[expose] public section

open scoped ContDiff

namespace CftAnyons

attribute [local instance] LieRing.ofAssociativeRing

namespace LocalMobiusNet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vectors of finite energy: the algebraic span of the weight spaces of the rotations. It is
dense, and it is not closed in general. `db: finite-energy-space` -/
abbrev finiteEnergySpace (A : LocalMobiusNet H) : Submodule ℂ H :=
  ⨆ n : ℤ, rotationWeightSpace A.U n

/-- `U` extends the Möbius representation of the net to a projective representation of the
orientation-preserving diffeomorphisms of the circle that is continuous along smooth families,
implements the diffeomorphisms on the net, and commutes with the algebra of an arc whose points `g`
fixes. A net is diffeomorphism covariant if there is such a `U`.
`db: diffeomorphism-extension` -/
def IsDiffeomorphismExtension (A : LocalMobiusNet H)
    (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) : Prop :=
  LocalImplementers A.toCircleNet circleDiffeoGroup U ∧ IsProjectivelyContinuous U ∧
    (∀ (g : circleDiffeoGroup) (I : ProperArc), (∀ p ∈ (I : Set (OnePoint ℝ)), g.val p = p) →
      (U g : H →L[ℂ] H) ∈ (A.algebras I).commutant) ∧
    ∀ m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ, ∃ g : circleDiffeoGroup,
      (∀ p, g.val p = m • p) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (U g : H →L[ℂ] H) = z • (A.U m : H →L[ℂ] H)

/-- `db: diffeomorphism-extension` -/
theorem isDiffeomorphismCovariant_iff (A : LocalMobiusNet H) :
    A.IsDiffeomorphismCovariant ↔ ∃ U, A.IsDiffeomorphismExtension U :=
  Iff.rfl

/-- The operators `L n` on the vectors of finite energy give the infinitesimal action of `U`. Let
`g t` be diffeomorphisms with jointly smooth lifts `F t` in turns, let `F 0` be the identity and
`f = ∂ₜ F 0` the velocity. Then there are phases `z t` with `z 0 • U (g 0) = 1` such that for every
vector `v` of finite energy the series `T(f) v = 2 π ∑ₙ f̂(n) L n v` converges unconditionally and
the derivative of `t ↦ z t • U (g t) v` at `0` is `i T(f) v`. Here
`f̂(n) = ∫₀¹ f(x) exp (-2 π i n x) dx`. `db: infinitesimal-diffeomorphism-action` -/
def IsInfinitesimalAction (A : LocalMobiusNet H) (U : circleDiffeoGroup → unitary (H →L[ℂ] H))
    (L : ℤ → Module.End ℂ A.finiteEnergySpace) : Prop :=
  ∀ (g : ℝ → circleDiffeoGroup) (F : ℝ → ℝ → ℝ),
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) →
    (∀ t x, (g t).val (circleTurnPoint x) = circleTurnPoint (F t x)) → (∀ x, F 0 x = x) →
    ∃ z : ℝ → ℂ, (∀ t, ‖z t‖ = 1) ∧ z 0 • (U (g 0) : H →L[ℂ] H) = 1 ∧
      ∀ v : A.finiteEnergySpace, ∃ ξ : H,
        HasSum (fun n : ℤ ↦ (2 * Real.pi * ∫ x in (0 : ℝ)..1, (deriv (fun t ↦ F t x) 0 : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * n * x))) • (L n v : H)) ξ ∧
        HasDerivAt (fun t ↦ z t • (U (g t) : H →L[ℂ] H) v) (Complex.I • ξ) 0

/-- The net has the central charge `c`: some extension of its Möbius representation to the
diffeomorphisms has an infinitesimal action by operators that satisfy the Virasoro relations with
the central element `c`. The number `c` is unique, see
`CftAnyons.LocalMobiusNet.HasCentralCharge.unique`. `db: net-central-charge` -/
def HasCentralCharge (A : LocalMobiusNet H) (c : ℝ) : Prop :=
  ∃ (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) (L : ℤ → Module.End ℂ A.finiteEnergySpace),
    A.IsDiffeomorphismExtension U ∧ IsVirasoro ℂ L ((c : ℂ) • (1 : Module.End ℂ _)) ∧
      A.IsInfinitesimalAction U L

/-- A net with a central charge is diffeomorphism covariant. `db: net-central-charge` -/
theorem HasCentralCharge.isDiffeomorphismCovariant {A : LocalMobiusNet H} {c : ℝ}
    (h : A.HasCentralCharge c) : A.IsDiffeomorphismCovariant :=
  h.imp fun _ ⟨_, hU, _⟩ ↦ hU

end LocalMobiusNet

end CftAnyons
