/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocallyNormalFamily
public import CftAnyons.Defs.NetDynamics

/-! # Irreducible covariant sectors of a net on the circle

A sector is given by one map for every proper arc, rotations, a heat and a real spin. The structure
speaks of one sector. A list of sectors is a family of such data. -/

@[expose] public section

open ContinuousLinearMap Set

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- An irreducible covariant sector of the net `A` with rotations `R`: a compatible family `π` of
normal representations of the arc algebras on `K`, unitarily equivalent to the vacuum on every
proper arc (the DHR criterion), with rotations `U` that implement those of the net and whose full
turn is the scalar `e^{2πi spin}`, and a heat `X` of finite trace that commutes with `U`. The number
`spin` counts modulo one only. That `R` is a rotation representation of the net is not part of the
structure (`CircleNet.IsRotationCovariant`). No relation between `U` and `X` beyond the commutation
is asked; that `U x = stripUnitary X (2πx)` in a chiral theory is a separate hypothesis. The heat
has no unique fixed vector in general. D1 of `briefs/l68.md`. `db: covariant-sector` -/
structure CircleNet.IsCovariantSector (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H))
    (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (U : ℝ → unitary (K →L[ℂ] K))
    (X : K →L[ℂ] K) (spin : ℝ) : Prop where
  nontrivial : Nontrivial K
  /-- A compatible family of normal representations, one for every proper arc. -/
  family : A.IsLocallyNormalFamily univ π
  /-- The DHR criterion: on every proper arc the representation is the vacuum up to a unitary. -/
  localisable : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ)
  /-- Operators that commute with all represented observables are scalars. -/
  irreducible : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1
  map_add : ∀ x y, U (x + y) = U x * U y
  continuous : ∀ ξ : K, Continuous fun x ↦ (U x : K →L[ℂ] K) ξ
  /-- The full turn is a scalar. -/
  turn : (U 1 : K →L[ℂ] K) = Complex.exp (2 * Real.pi * spin * Complex.I) • 1
  /-- `U` implements the rotations of the net. -/
  covariant : ∀ (x : ℝ) (I : ProperArc), ∀ a ∈ A.algebras I,
    (U x : K →L[ℂ] K) * π I a * star (U x : K →L[ℂ] K) =
      π (mobiusRot (2 * Real.pi * x) • I) ((R x : H →L[ℂ] H) * a * star (R x : H →L[ℂ] H))
  nonneg : 0 ≤ X
  le_one : X ≤ 1
  injective : Function.Injective X
  extendedTraceNorm_rpow_ne_top : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤
  rotation_comp : ∀ x, (U x : K →L[ℂ] K) ∘L X = X ∘L (U x : K →L[ℂ] K)

end CftAnyons
