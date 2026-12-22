/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.CutCode
public import CftAnyons.Results.Nets.CutCode.FibreSums
import CftAnyons.Results.Nets.MovingVacuum

/-! # The code of the cuts is an isometry and covariant

On a grid that resolves the hats, the squares of the weights of all configurations add up to one and
the moving fibres at different configurations are orthogonal, so the code is an isometry. The shift
of the bins turns the code into the code after a rotation by one bin. This needs no condition on the
grid, because the law and the moving vacuum are covariant under all rotations. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor InnerProductSpace InnerProduct
open HilbertTensorPow

namespace MovingVacuumData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)
  {𝒟 J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {n g : ℕ}
  [NeZero n] (k : ℕ)

/-- On a grid that resolves the hats the code of the cuts is an isometry.
`module: cut-code.isometry` -/
theorem adjoint_comp_cutCode (hg : 0 < g) (hL : 64 * D.q * 4 ^ k ∣ n * g) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) :
    (D.cutCode k b B)† ∘L D.cutCode k b B = 1 := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 fun η ↦ ?_
  rw [cutCode_apply]
  exact D.norm_sum_cutLaw_smul_movingFibre k hg hL b B (norm_nonneg η)
    fun x ↦ (D.movingVacuum k _).norm_map η

/-- The shift of the bins acts on the code of the cuts as the rotation by one bin.
`module: cut-code.shift` -/
theorem shift_comp_cutCode (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    {S : 𝒟 →L[ℂ] 𝒟} (hS : IsBinShift B S) :
    S ∘L D.cutCode k b B = D.cutCode k b B ∘L (R (1 / n) : H →L[ℂ] H) := by
  ext η
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, cutCode_apply, cutCode_apply]
  exact D.shift_sum_cutLaw_smul_movingFibre k b B hS (v := fun x ↦ D.movingVacuum k x η)
    (v' := fun x ↦ D.movingVacuum k x ((R (1 / n) : H →L[ℂ] H) η))
    fun x ↦ D.movingVacuum_covariant (1 / n) η k x

end MovingVacuumData

end CftAnyons
