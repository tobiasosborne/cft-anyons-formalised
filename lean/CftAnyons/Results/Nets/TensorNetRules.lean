/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorNet
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.Results.Nets.TensorCommutation

/-! # Rules for the tensor product of two nets on the circle

Haag duality, strong additivity and rotation covariance pass to the tensor product of two nets. The
algebra of two arcs and its dual are the tensor products of those of the factors.
-/

@[expose] public section

open scoped CftAnyons

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


/-- The tensor product of two Haag dual nets is Haag dual. `module: tensor-net.haag` -/
theorem CircleNet.IsHaagDual.tensor {A : CircleNet H} {B : CircleNet K} (hA : A.IsHaagDual)
    (hB : B.IsHaagDual) : (A.tensor B).IsHaagDual := by
  sorry

/-- The tensor product of two strongly additive nets is strongly additive.
`module: tensor-net.additive` -/
theorem CircleNet.IsStronglyAdditive.tensor {A : CircleNet H} {B : CircleNet K}
    (hA : A.IsStronglyAdditive) (hB : B.IsStronglyAdditive) : (A.tensor B).IsStronglyAdditive := by
  sorry

/-- The tensor products of the rotations of two nets are rotations of the tensor product of the
nets. `module: tensor-net.rotation` -/
theorem CircleNet.IsRotationCovariant.tensor {A : CircleNet H} {B : CircleNet K}
    {R : ℝ → unitary (H →L[ℂ] H)} {S : ℝ → unitary (K →L[ℂ] K)}
    {T : ℝ → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)} (hR : A.IsRotationCovariant R)
    (hS : B.IsRotationCovariant S)
    (hT : ∀ x, (T x : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map (R x : H →L[ℂ] H) (S x)) :
    (A.tensor B).IsRotationCovariant T := by
  sorry

/-- The algebra of two arcs in the tensor product of two nets is the tensor product of the algebras
of the two arcs. `module: tensor-net.two_arc_algebra` -/
theorem CircleNet.twoArcAlgebra_tensor (A : CircleNet H) (B : CircleNet K) (I₁ I₂ : ProperArc) :
    (A.tensor B).twoArcAlgebra I₁ I₂ =
      vonNeumannTensor (A.twoArcAlgebra I₁ I₂) (B.twoArcAlgebra I₁ I₂) := by
  sorry

/-- The dual algebra of two arcs in the tensor product of two nets is the tensor product of the
dual algebras of the two arcs. `module: tensor-net.two_arc_dual` -/
theorem CircleNet.twoArcDual_tensor (A : CircleNet H) (B : CircleNet K) (I₁ I₂ : ProperArc) :
    (A.tensor B).twoArcDual I₁ I₂ =
      vonNeumannTensor (A.twoArcDual I₁ I₂) (B.twoArcDual I₁ I₂) := by
  sorry

end CftAnyons
