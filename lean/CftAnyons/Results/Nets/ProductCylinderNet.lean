/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TensorCylinderNet
import CftAnyons.Results.Nets.ReflectedNet
import CftAnyons.Results.Nets.TensorHeat
import CftAnyons.Results.Nets.TensorImplementers
import CftAnyons.Results.Nets.TensorNetRules
import CftAnyons.Results.Nets.TensorSplit
import CftAnyons.Results.Nets.TensorTwoInterval

/-! # The net on the cylinder of two completely rational chiral nets

Two local Möbius-covariant nets give a net on the cylinder, one for each light ray. If both satisfy
the hypotheses of the uniform inverse theorem in the chiral case, then the net on the cylinder
satisfies the hypotheses of the full case. With `a_R = t - x` and `a_L = t + x` the time evolution
is the tensor product of the two evolutions, and the rotation of the time-zero circle by `x` turns
is the tensor product of the rotations by `x` and by `-x` turns.
-/

@[expose] public section

open Set

universe u

open scoped CftAnyons

namespace CftAnyons

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


/-- The tensor product of two completely rational nets on the circle is completely rational, with
the tensor products of the rotations and of the heats. `module: product-cylinder-net.tensor` -/
theorem IsCompletelyRationalVacuumNet.tensor {A : CircleNet H} {B : CircleNet K}
    {R : ℝ → unitary (H →L[ℂ] H)} {S : ℝ → unitary (K →L[ℂ] K)}
    {T : ℝ → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)} {X : H →L[ℂ] H} {Y : K →L[ℂ] K}
    (hA : IsCompletelyRationalVacuumNet A R X) (hB : IsCompletelyRationalVacuumNet B S Y)
    (hT : ∀ x, (T x : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map (R x : H →L[ℂ] H) (S x)) :
    IsCompletelyRationalVacuumNet (A.tensor B) T (HilbertTensor.map X Y) where
  dynamics := hA.dynamics.tensor hB.dynamics hT
  rotation := hA.rotation.tensor hB.rotation hT
  haag := hA.haag.tensor hB.haag
  additive := hA.additive.tensor hB.additive
  implementers := by
    obtain ⟨U, hU, hU'⟩ := hA.implementers
    obtain ⟨V, hV, hV'⟩ := hB.implementers
    exact ⟨fun g ↦ ⟨HilbertTensor.map (U g : H →L[ℂ] H) (V g),
      HilbertTensor.map_mem_unitary (U g).2 (V g).2⟩, hU.tensor hV fun _ ↦ rfl,
      hU'.tensor hV' fun _ ↦ rfl⟩
  split := hA.split.tensor hB.split
  index := hA.hasFiniteTwoIntervalIndex_tensor hB

namespace LocalMobiusNet

variable (A : LocalMobiusNet H) (B : LocalMobiusNet K)

/-- If `φR` lifts `gR` and `φL` lifts `gL`, the operator `U_A(gL) ⊗ U_B(gR)` implements the pair
`(φR, φL)`. `module: product-cylinder-net.implements` -/
theorem tensorCylinderNet_implements {φR φL : ℝ → ℝ}
    {gR gL : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ}
    (hR : ∀ θ, Circle.exp (φR θ) = netCayley (gR • netCayley.symm (Circle.exp θ)))
    (hL : ∀ θ, Circle.exp (φL θ) = netCayley (gL • netCayley.symm (Circle.exp θ))) :
    (A.toCircleNet.tensorCylinderNet B.toCircleNet).Implements
      (HilbertTensor.map (A.U gL : H →L[ℂ] H) (B.U gR : K →L[ℂ] K)) φR φL := by
  sorry

/-- The net on the cylinder of two local Möbius-covariant nets is covariant under pairs of lifted
Möbius maps. `module: product-cylinder-net.mobius` -/
theorem tensorCylinderNet_isMobiusCovariant :
    (A.toCircleNet.tensorCylinderNet B.toCircleNet).IsMobiusCovariant := by
  rintro φR φL ⟨-, gR, hR⟩ ⟨-, gL, hL⟩
  exact ⟨⟨_, HilbertTensor.map_mem_unitary (A.U gL).2 (B.U gR).2⟩,
    A.tensorCylinderNet_implements B hR hL⟩

/-- The tensor products of the rotations by the same angle implement cylinder time.
`module: product-cylinder-net.time` -/
theorem tensorCylinderNet_isTimeCovariant :
    (A.toCircleNet.tensorCylinderNet B.toCircleNet).IsTimeCovariant fun s ↦
      HilbertTensor.map (A.U (mobiusRot s) : H →L[ℂ] H) (B.U (mobiusRot s) : K →L[ℂ] K) := by
  have h (s θ : ℝ) : Circle.exp (θ + s) =
      netCayley (mobiusRot s • netCayley.symm (Circle.exp θ)) := by
    rw [netCayley_rot_smul, Homeomorph.apply_symm_apply, Circle.exp_add, mul_comm]
  exact fun s ↦ A.tensorCylinderNet_implements B (h s) (h s)

variable {A B}

/-- If two local Möbius-covariant nets satisfy the hypotheses of the uniform inverse theorem in the
chiral case, with heats `X` and `Y`, then the net on the cylinder with the first net on the left and
the second on the right light ray satisfies the hypotheses of the full case, with the heat `X ⊗ Y`.
The rotation of the time-zero circle by `x` turns is `U_A` of the rotation by `x` turns tensor `U_B`
of the rotation by `-x` turns. `module: product-cylinder-net.hypotheses` -/
theorem tensorCylinderNet_hypotheses {X : H →L[ℂ] H} {Y : K →L[ℂ] K}
    (hA : IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X)
    (hX : ∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t)
    (hB : IsCompletelyRationalVacuumNet B.toCircleNet (fun x ↦ B.U (mobiusRot (2 * Real.pi * x))) Y)
    (hY : ∀ t : ℝ, (B.U (mobiusRot t) : K →L[ℂ] K) = stripUnitary Y t)
    {Rot : ℝ → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)}
    (hRot : ∀ x : ℝ, (Rot x : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map
      (A.U (mobiusRot (2 * Real.pi * x)) : H →L[ℂ] H)
      (B.U (mobiusRot (2 * Real.pi * -x)) : K →L[ℂ] K)) :
    IsCompletelyRationalVacuumNet (A.toCircleNet.tensorCylinderNet B.toCircleNet).timeZeroNet Rot
        (HilbertTensor.map X Y) ∧
      (A.toCircleNet.tensorCylinderNet B.toCircleNet).IsMobiusCovariant ∧
      (A.toCircleNet.tensorCylinderNet B.toCircleNet).IsTimeCovariant
        (stripUnitary (HilbertTensor.map X Y)) := by
  refine ⟨?_, A.tensorCylinderNet_isMobiusCovariant B, fun s ↦ ?_⟩
  · rw [CircleNet.timeZeroNet_tensorCylinderNet]
    exact hA.tensor hB.reflect hRot
  · rw [hA.dynamics.stripUnitary_map hB.dynamics, ← hX, ← hY]
    exact A.tensorCylinderNet_isTimeCovariant B s

/-- If no arc algebra of the two nets is commutative, then the algebra of a double cone determines
its two arcs, monotonically. So neither light ray acts trivially.
`module: product-cylinder-net.arcs` -/
theorem arcs_le_of_tensorCylinderNet_algebras_le
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b)
    (hB : ∀ I : ProperArc, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b)
    {O O' : DoubleCone} (h : (A.toCircleNet.tensorCylinderNet B.toCircleNet).algebras O ≤
      (A.toCircleNet.tensorCylinderNet B.toCircleNet).algebras O') :
    O.leftArc ≤ O'.leftArc ∧ O.rightArc ≤ O'.rightArc := by
  sorry

end LocalMobiusNet

end CftAnyons
