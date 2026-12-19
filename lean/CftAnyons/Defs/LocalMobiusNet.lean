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

/-- Membership of a local algebra is transported by unitary conjugation.
`db: local-mobius-net` -/
theorem mem_algebras_iff_conj_mem (A : LocalMobiusNet H) (g : PSL) (I : ProperArc)
    (T : H →L[ℂ] H) :
    T ∈ A.algebras I ↔
      (A.U g : H →L[ℂ] H) * T * star (A.U g : H →L[ℂ] H) ∈ A.algebras (g • I) := by
  let u : H →L[ℂ] H := A.U g
  let conjugate : (H →L[ℂ] H) → (H →L[ℂ] H) := fun X ↦ u * X * star u
  have hc : conjugate '' (A.algebras I : Set (H →L[ℂ] H)) = A.algebras (g • I) := by
    have h := A.covariance g I
    rw [map_inv, show (↑(A.U g)⁻¹ : H →L[ℂ] H) = star u from Unitary.coe_star] at h
    exact h
  have cancel (X : H →L[ℂ] H) : star u * conjugate X * u = X := calc
    _ = (star u * u) * X * (star u * u) := by simp only [conjugate, mul_assoc]
    _ = X := by
      have hu : star u * u = 1 := Unitary.coe_star_mul_self (A.U g)
      rw [hu, one_mul, mul_one]
  change T ∈ (A.algebras I : Set (H →L[ℂ] H)) ↔ conjugate T ∈ (A.algebras (g • I) :
    Set (H →L[ℂ] H))
  rw [← hc]
  have hleft : Function.LeftInverse (fun X ↦ star u * X * u) conjugate := cancel
  exact hleft.injective.mem_set_image.symm

open scoped Pointwise in
private theorem star_localUnion (A : LocalMobiusNet H) :
    star (⋃ I : ProperArc, (A.algebras I : Set (H →L[ℂ] H))) =
      ⋃ I : ProperArc, (A.algebras I : Set (H →L[ℂ] H)) := by
  have h {T : H →L[ℂ] H} (hT : T ∈ ⋃ I : ProperArc, (A.algebras I : Set (H →L[ℂ] H))) :
      star T ∈ ⋃ I : ProperArc, (A.algebras I : Set (H →L[ℂ] H)) := by
    obtain ⟨I, hI⟩ := Set.mem_iUnion.mp hT
    exact Set.mem_iUnion.mpr ⟨I, star_mem hI⟩
  ext T
  rw [Set.mem_star]
  exact ⟨fun hT ↦ by simpa only [star_star] using h hT, h⟩

private noncomputable def localBicommutant (A : LocalMobiusNet H) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ
    (⋃ I : ProperArc, (A.algebras I : Set (H →L[ℂ] H))))

open scoped Pointwise in
private theorem coe_bicommutant (A : LocalMobiusNet H) :
    (localBicommutant A : Set (H →L[ℂ] H)) =
      (⋃ I : ProperArc, (A.algebras I : Set (H →L[ℂ] H))).centralizer.centralizer := by
  rw [localBicommutant, StarSubalgebra.coe_centralizer_centralizer, star_localUnion, Set.union_self]

/-- The von Neumann algebra generated by all local algebras. `db: net-global-algebra` -/
@[no_expose] noncomputable def globalAlgebra (A : LocalMobiusNet H) : VonNeumannAlgebra H where
  toStarSubalgebra := localBicommutant A
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (localBicommutant A : Set (H →L[ℂ] H))) =
      (localBicommutant A : Set (H →L[ℂ] H))
    rw [coe_bicommutant, Set.centralizer_centralizer_centralizer]

/-- The underlying set of the global algebra is the bicommutant of the union.
`db: net-global-algebra` -/
theorem coe_globalAlgebra (A : LocalMobiusNet H) :
    (A.globalAlgebra : Set (H →L[ℂ] H)) =
      (⋃ I : ProperArc, (A.algebras I : Set (H →L[ℂ] H))).centralizer.centralizer :=
  coe_bicommutant A

/-- Every local algebra is contained in the global algebra. `db: net-global-algebra` -/
theorem algebras_le_globalAlgebra (A : LocalMobiusNet H) (I : ProperArc) :
    A.algebras I ≤ A.globalAlgebra := by
  intro T hT
  rw [← SetLike.mem_coe, coe_globalAlgebra]
  exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨I, hT⟩)

/-- The global algebra is the least von Neumann algebra containing all local algebras.
`db: net-global-algebra` -/
theorem globalAlgebra_le (A : LocalMobiusNet H) {M : VonNeumannAlgebra H}
    (h : ∀ I : ProperArc, A.algebras I ≤ M) : A.globalAlgebra ≤ M := by
  change (A.globalAlgebra : Set (H →L[ℂ] H)) ⊆ M
  rw [coe_globalAlgebra, ← M.centralizer_centralizer]
  exact Set.centralizer_subset (Set.centralizer_subset (Set.iUnion_subset h))

/-- The orbit of the vacuum under the global algebra is dense. `db: net-global-algebra` -/
theorem vacuum_cyclic_globalAlgebra (A : LocalMobiusNet H) :
    Dense ((fun T : H →L[ℂ] H ↦ T A.vacuum) '' (A.globalAlgebra : Set (H →L[ℂ] H))) := by
  rw [coe_globalAlgebra]
  exact A.vacuum_cyclic

end LocalMobiusNet

end CftAnyons
