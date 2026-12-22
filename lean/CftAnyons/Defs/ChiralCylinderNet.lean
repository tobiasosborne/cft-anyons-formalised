/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CylinderNet

/-! # Nets on the circle viewed on the cylinder

A net on the circle gives a net on the cylinder through the left arcs of double cones. The right
light ray acts trivially.
-/

@[expose] public section

open Set

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The net on the cylinder that assigns to a double cone the algebra of its left arc.
`db: chiral-cylinder-net` -/
noncomputable def CircleNet.toCylinderNet (B : CircleNet H) : CylinderNet H where
  algebras := ⟨fun O ↦ B.algebras O.leftArc, B.algebras.monotone.comp DoubleCone.leftArc_mono⟩
  locality h := B.locality (DoubleCone.leftArc_disjoint h)
  vacuum := B.vacuum
  vacuum_norm := B.vacuum_norm

/-- The algebras of a net on the circle viewed on the cylinder. `db: chiral-cylinder-net` -/
@[simp] theorem CircleNet.toCylinderNet_algebras (B : CircleNet H) (O : DoubleCone) :
    B.toCylinderNet.algebras O = B.algebras O.leftArc := rfl

/-- The time-zero net of a net on the circle viewed on the cylinder is the net itself.
`db: chiral-cylinder-net` -/
@[simp] theorem CircleNet.timeZeroNet_toCylinderNet (B : CircleNet H) :
    B.toCylinderNet.timeZeroNet = B := by
  have h : B.toCylinderNet.timeZeroNet.algebras = B.algebras := by
    ext1
    funext I
    exact congrArg B.algebras (DoubleCone.leftArc_timeZeroCone I)
  cases B
  simpa only [CylinderNet.timeZeroNet, CircleNet.toCylinderNet, CircleNet.mk.injEq, and_true]
    using h

namespace LocalMobiusNet

/-- The representing unitary of `g` implements every pair whose second factor lifts `g`.
`db: chiral-cylinder-net` -/
theorem toCylinderNet_implements (A : LocalMobiusNet H) {φR φL : ℝ → ℝ}
    {g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ}
    (hg : ∀ θ, Circle.exp (φL θ) = netCayley (g • netCayley.symm (Circle.exp θ))) :
    A.toCircleNet.toCylinderNet.Implements (A.U g : H →L[ℂ] H) φR φL := by
  intro O O' h
  have hc := A.covariance g O.leftArc
  rw [map_inv, show (↑(A.U g)⁻¹ : H →L[ℂ] H) = star (A.U g : H →L[ℂ] H) from
    Unitary.coe_star, ← DoubleCone.leftArc_image hg h] at hc
  exact hc

/-- A local Möbius-covariant net viewed on the cylinder is covariant under pairs of lifted Möbius
maps. `db: chiral-cylinder-net` -/
theorem toCylinderNet_isMobiusCovariant (A : LocalMobiusNet H) :
    A.toCircleNet.toCylinderNet.IsMobiusCovariant := by
  rintro φR φL - ⟨-, g, hg⟩
  exact ⟨A.U g, A.toCylinderNet_implements hg⟩

/-- The rotations of a local Möbius-covariant net implement cylinder time.
`db: chiral-cylinder-net` -/
theorem toCylinderNet_isTimeCovariant (A : LocalMobiusNet H) :
    A.toCircleNet.toCylinderNet.IsTimeCovariant fun s ↦ (A.U (mobiusRot s) : H →L[ℂ] H) := by
  refine fun s ↦ A.toCylinderNet_implements fun θ ↦ ?_
  rw [netCayley_rot_smul, Homeomorph.apply_symm_apply, Circle.exp_add, mul_comm]

end LocalMobiusNet

/-- For the trivial net on the circle, viewed on the cylinder, all hypotheses of the generation of
double-cone algebras by time translates hold together. `db: chiral-cylinder-net` -/
theorem trivialCircleNet_toCylinderNet_hypotheses :
    trivialCircleNet.toCylinderNet.IsMobiusCovariant ∧
      trivialCircleNet.toCylinderNet.timeZeroNet.IsInnerContinuous ∧
      trivialCircleNet.toCylinderNet.timeZeroNet.IsStronglyAdditive ∧
      trivialCircleNet.toCylinderNet.IsTimeCovariant fun _ ↦ 1 := by
  rw [CircleNet.timeZeroNet_toCylinderNet]
  have ht := trivialMobiusNet.toCylinderNet_isTimeCovariant
  simp only [trivialMobiusNet_U, MonoidHom.one_apply, OneMemClass.coe_one] at ht
  exact ⟨trivialMobiusNet.toCylinderNet_isMobiusCovariant, trivialCircleNet_isInnerContinuous,
    trivialCircleNet_isStronglyAdditive, ht⟩

end CftAnyons
