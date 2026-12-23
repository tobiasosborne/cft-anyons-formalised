/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.TensorNet
import CftAnyons.Results.Nets.SmoothProjectiveContinuity

/-! # Implementers of diffeomorphisms on a tensor product of nets

The tensor products of local implementers implement the same homeomorphisms on the tensor product of
the nets, and projective continuity passes to them.
-/

@[expose] public section

open scoped CftAnyons

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


/-- The tensor products of the local implementers of two nets are local implementers of the tensor
product of the nets. `module: tensor-implementers.main` -/
theorem LocalImplementers.tensor {A : CircleNet H} {B : CircleNet K}
    {G : Subgroup (OnePoint ℝ ≃ₜ OnePoint ℝ)} {U : G → unitary (H →L[ℂ] H)}
    {V : G → unitary (K →L[ℂ] K)} {W : G → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)}
    (hU : LocalImplementers A G U) (hV : LocalImplementers B G V)
    (hW : ∀ g, (W g : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map (U g : H →L[ℂ] H) (V g)) :
    LocalImplementers (A.tensor B) G W := by
  sorry

/-- The tensor products of two projectively continuous families of unitaries are projectively
continuous. `module: tensor-implementers.continuous` -/
theorem IsProjectivelyContinuous.tensor {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    {V : circleDiffeoGroup → unitary (K →L[ℂ] K)}
    {W : circleDiffeoGroup → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)} (hU : IsProjectivelyContinuous U)
    (hV : IsProjectivelyContinuous V)
    (hW : ∀ g, (W g : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map (U g : H →L[ℂ] H) (V g)) :
    IsProjectivelyContinuous W := by
  sorry

end CftAnyons
