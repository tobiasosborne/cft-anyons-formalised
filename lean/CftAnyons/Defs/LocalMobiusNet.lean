/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusAction
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # Local Möbius-covariant nets of von Neumann algebras -/

@[expose] public section

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every negative-integer character space of the counterclockwise rotations is zero.
`db: net-positive-energy` -/
def HasPositiveRotationEnergy (U : PSL →* unitary (H →L[ℂ] H)) : Prop :=
  ∀ (n : ℤ), n < 0 → ∀ ξ : H,
    (∀ θ : ℝ, (U (mobiusRot θ) : H →L[ℂ] H) ξ =
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) • ξ) → ξ = 0

/-- A local net on proper circle arcs with strongly continuous Möbius covariance,
positive rotation energy and a cyclic unit vacuum. `db: local-mobius-net` -/
structure LocalMobiusNet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The inclusion-monotone assignment of local von Neumann algebras. -/
  algebras : ProperArc →o VonNeumannAlgebra H
  /-- Operators localized in disjoint arcs commute. -/
  locality {I J : ProperArc} :
    Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
      ∀ a ∈ algebras I, ∀ b ∈ algebras J, Commute a b
  /-- The unitary representation of the orientation-preserving Möbius group. -/
  U : PSL →* unitary (H →L[ℂ] H)
  /-- Strong continuity means norm continuity of every vector orbit. -/
  stronglyContinuous : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ
  /-- Conjugation by the implementing unitary carries each local algebra onto the image algebra. -/
  covariance (g : PSL) (I : ProperArc) :
    (fun T : H →L[ℂ] H ↦ (U g : H →L[ℂ] H) * T * (U g⁻¹ : H →L[ℂ] H)) ''
      (algebras I : Set (H →L[ℂ] H)) = (algebras (g • I) : Set (H →L[ℂ] H))
  /-- Nonnegative rotation energy in the counterclockwise parametrization. -/
  positiveEnergy : HasPositiveRotationEnergy U
  /-- The distinguished vacuum vector. -/
  vacuum : H
  /-- The vacuum is normalized. -/
  vacuum_norm : ‖vacuum‖ = 1
  /-- The vacuum is fixed by the representation. -/
  vacuum_invariant : ∀ g, (U g : H →L[ℂ] H) vacuum = vacuum
  /-- The vacuum is cyclic for the global algebra, the bicommutant of the union of local
  algebras. -/
  vacuum_cyclic : Dense ((fun T : H →L[ℂ] H ↦ T vacuum) ''
    Set.centralizer (Set.centralizer (⋃ I : ProperArc, (algebras I : Set (H →L[ℂ] H)))))

namespace LocalMobiusNet

/-- The invariant vectors form the vacuum line. This is the invariant-vector condition for
irreducibility. `db: net-vacuum-uniqueness` -/
def HasUniqueVacuum (A : LocalMobiusNet H) : Prop :=
  ∀ ξ : H, (∀ g, (A.U g : H →L[ℂ] H) ξ = ξ) → ∃ z : ℂ, ξ = z • A.vacuum

/-- Locality places the algebra of an arc inside the commutant of its complementary arc.
`db: local-mobius-net` -/
theorem le_commutant_compl (A : LocalMobiusNet H) (I : ProperArc) :
    A.algebras I ≤ (A.algebras I.compl).commutant := by
  intro a ha
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb ↦
    (A.locality I.disjoint_compl a ha b hb).symm.eq

/-- The algebra of a rotated arc is the unitary conjugate of the original algebra.
`db: local-mobius-net` -/
theorem rotation_covariance (A : LocalMobiusNet H) (I : ProperArc) (θ : ℝ) :
    (fun T : H →L[ℂ] H ↦ (A.U (mobiusRot θ) : H →L[ℂ] H) * T *
        (A.U (mobiusRot θ)⁻¹ : H →L[ℂ] H)) '' (A.algebras I : Set (H →L[ℂ] H)) =
      (A.algebras (mobiusRot θ • I) : Set (H →L[ℂ] H)) := A.covariance _ _

end LocalMobiusNet

end CftAnyons
