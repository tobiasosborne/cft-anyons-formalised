/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.DoubleCone
public import CftAnyons.Defs.LiftedMobius
import CftAnyons.Defs.CellArcCompact

/-! # Nets of von Neumann algebras on the cylinder

A net on the cylinder assigns algebras to double cones. Its time-zero net is a net on the circle.
Covariance under lifted Möbius maps and under cylinder time are separate predicates.
-/

@[expose] public section

open Set

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A local net on the double cones of the cylinder with a unit vacuum: isotony, locality and a
vector of norm one, nothing else. `db: cylinder-net` -/
structure CylinderNet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The inclusion-monotone assignment of local von Neumann algebras (isotony). -/
  algebras : DoubleCone →o VonNeumannAlgebra H
  /-- Operators localised in spacelike double cones commute. -/
  locality {O₁ O₂ : DoubleCone} :
    (O₁ : Set (ℝ × ℝ)) ⊆ cylinderCausalCompl (O₂ : Set (ℝ × ℝ)) →
      ∀ a ∈ algebras O₁, ∀ b ∈ algebras O₂, Commute a b
  /-- The distinguished vacuum vector. -/
  vacuum : H
  /-- The vacuum is normalised. -/
  vacuum_norm : ‖vacuum‖ = 1

namespace CylinderNet

/-- The time-zero net: the algebra of an arc is the algebra of its time-zero cone.
`db: time-zero-net` -/
def timeZeroNet (A : CylinderNet H) : CircleNet H where
  algebras := ⟨fun I ↦ A.algebras I.timeZeroCone,
    A.algebras.monotone.comp ProperArc.timeZeroCone_mono⟩
  locality h := A.locality (ProperArc.timeZeroCone_subset_causalCompl h)
  vacuum := A.vacuum
  vacuum_norm := A.vacuum_norm

/-- The algebras of the time-zero net. `db: time-zero-net` -/
@[simp] theorem timeZeroNet_algebras (A : CylinderNet H) (I : ProperArc) :
    A.timeZeroNet.algebras I = A.algebras I.timeZeroCone := rfl

/-- The operator `u` implements the pair `(φR, φL)`: conjugation by `u` carries the algebra of a
double cone onto the algebra of its image, whenever the image is a double cone.
`db: cylinder-net-implements` -/
def Implements (A : CylinderNet H) (u : H →L[ℂ] H) (φR φL : ℝ → ℝ) : Prop :=
  ∀ O O' : DoubleCone, (O' : Set (ℝ × ℝ)) = Prod.map φR φL '' (O : Set (ℝ × ℝ)) →
    (fun T : H →L[ℂ] H ↦ u * T * star u) '' (A.algebras O : Set (H →L[ℂ] H)) =
      (A.algebras O' : Set (H →L[ℂ] H))

/-- Every pair of lifted Möbius maps is implemented by some unitary.
`db: cylinder-net-covariant` -/
def IsMobiusCovariant (A : CylinderNet H) : Prop :=
  ∀ φR φL : ℝ → ℝ, IsLiftedMobius φR → IsLiftedMobius φL →
    ∃ u : unitary (H →L[ℂ] H), A.Implements u φR φL

/-- The operators `V s` implement the time translations `(a_R, a_L) ↦ (a_R + s, a_L + s)`.
`db: cylinder-net-time` -/
def IsTimeCovariant (A : CylinderNet H) (V : ℝ → H →L[ℂ] H) : Prop :=
  ∀ s : ℝ, A.Implements (V s) (· + s) (· + s)

/-- An operator that implements the spatial translation by `x` turns acts on the time-zero net as
the covariance clause of `CircleNet.IsRotationCovariant` asks. `db: time-zero-net` -/
theorem timeZeroNet_covariant_of_implements (A : CylinderNet H) {u : H →L[ℂ] H} {x : ℝ}
    (h : A.Implements u (· - 2 * Real.pi * x) (· + 2 * Real.pi * x)) (I : ProperArc) :
    (fun T : H →L[ℂ] H ↦ u * T * star u) '' (A.timeZeroNet.algebras I : Set (H →L[ℂ] H)) =
      (A.timeZeroNet.algebras (mobiusRot (2 * Real.pi * x) • I) : Set (H →L[ℂ] H)) :=
  h _ _ (ProperArc.coe_timeZeroCone_mobiusRot_smul _ I)

private theorem nonempty_compactlyInside (I : ProperArc) :
    {J : ProperArc | J.CompactlyInside I}.Nonempty := by
  obtain ⟨_, j, r, hr, hrn, h⟩ :=
    (exists_cellArc_compactlyInside I (Filter.tendsto_add_atTop_nat 1)).exists
  exact ⟨_, h⟩

/-- A commutative von Neumann algebra gives a constant net, which is covariant and has an inner
continuous and strongly additive time-zero net. `db: cylinder-net` -/
theorem exists_const (M : VonNeumannAlgebra H) (hM : ∀ a ∈ M, ∀ b ∈ M, Commute a b)
    (Ω : H) (hΩ : ‖Ω‖ = 1) :
    ∃ A : CylinderNet H, (∀ O, A.algebras O = M) ∧ A.vacuum = Ω ∧ A.IsMobiusCovariant ∧
      A.IsTimeCovariant (fun _ ↦ 1) ∧ A.timeZeroNet.IsInnerContinuous ∧
      A.timeZeroNet.IsStronglyAdditive := by
  let A : CylinderNet H :=
    { algebras := ⟨fun _ ↦ M, monotone_const⟩
      locality := fun _ ↦ hM
      vacuum := Ω
      vacuum_norm := hΩ }
  have hone (φR φL : ℝ → ℝ) : A.Implements 1 φR φL := fun _ _ _ ↦ by simp [A]
  refine ⟨A, fun _ ↦ rfl, rfl, fun φR φL _ _ ↦ ⟨1, hone φR φL⟩, fun _ ↦ hone _ _,
    fun I ↦ ?_, fun I I₁ I₂ p _ _ ↦ ?_⟩
  · change (M : Set (H →L[ℂ] H)) = centralizer (centralizer
      (⋃ J ∈ {J : ProperArc | J.CompactlyInside I}, (M : Set (H →L[ℂ] H))))
    rw [biUnion_const (nonempty_compactlyInside I), M.centralizer_centralizer]
  · change (M : Set (H →L[ℂ] H)) = centralizer (centralizer ((M : Set (H →L[ℂ] H)) ∪ M))
    rw [union_self, M.centralizer_centralizer]

end CylinderNet

end CftAnyons
