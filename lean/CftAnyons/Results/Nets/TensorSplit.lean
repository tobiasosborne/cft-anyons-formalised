/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TensorNet
import CftAnyons.Results.Nets.TensorCommutation

/-! # The split property of a tensor product of nets

The tensor product of two type I factors is a type I factor. So the tensor product of two nets with
the split property has the split property.
-/

@[expose] public section

universe u

open scoped CftAnyons

namespace CftAnyons

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


/-- The tensor product of two type I factors is a type I factor.
`module: tensor-split.factor` -/
theorem IsTypeIFactor.tensor {F : VonNeumannAlgebra H} {G : VonNeumannAlgebra K}
    (hF : IsTypeIFactor F) (hG : IsTypeIFactor G) : IsTypeIFactor (vonNeumannTensor F G) := by
  sorry

/-- The tensor product of two nets with the split property has the split property.
`module: tensor-split.main` -/
theorem CircleNet.HasSplitProperty.tensor {A : CircleNet H} {B : CircleNet K}
    (hA : A.HasSplitProperty) (hB : B.HasSplitProperty) : (A.tensor B).HasSplitProperty := by
  sorry

end CftAnyons
