/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingSpace
public import CftAnyons.Results.Fusion.RingLocality

/-!
# Arc operators on the ring space are linear in the gate

Module `sector-clock-form`, step ⟨1⟩4 (a): the operator of a gate on an arc of the ring is linear in
the gate. Its adjoint is the operator of the adjoint gate by `adjoint_ringOp_arcOp`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing ContinuousLinearMap
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  (z : Center C) (a' X X' : C) [ExactPairing z.1 a'] [ExactPairing X X']
  {k m M : ℕ} (h : k + m = M) (j : ℤ)

/-- The arc operator on the ring space, as a linear map of the gate. -/
private noncomputable def arcLin : (tensorPow X k ⟶ tensorPow X k) →ₗ[ℂ]
    (RingSpace z a' X M →L[ℂ] RingSpace z a' X M) where
  toFun T := ringOp a' (arcOp z X X' h j T)
  map_add' S T := congrArg (ringOp a') (arcOp_add z X X' h j S T)
  map_smul' c T := congrArg (ringOp a') (arcOp_smul z X X' h j T c)

/-- The arc operator of a sum of gates. `module: sector-clock-form.form` -/
theorem ringOp_arcOp_sum {ι : Type*} (s : Finset ι) (F : ι → (tensorPow X k ⟶ tensorPow X k)) :
    ringOp a' (arcOp z X X' h j (∑ i ∈ s, F i)) = ∑ i ∈ s, ringOp a' (arcOp z X X' h j (F i)) :=
  map_sum (arcLin z a' X X' h j) F s

/-- The arc operator of the zero gate. `module: sector-clock-form.form` -/
theorem ringOp_arcOp_zero : ringOp a' (arcOp z X X' h j 0) = 0 :=
  map_zero (arcLin z a' X X' h j)

/-- The arc operator of a negative gate. `module: sector-clock-form.form` -/
theorem ringOp_arcOp_neg (T : tensorPow X k ⟶ tensorPow X k) :
    ringOp a' (arcOp z X X' h j (-T)) = -ringOp a' (arcOp z X X' h j T) :=
  map_neg (arcLin z a' X X' h j) T

/-- The arc operator of a difference of gates. `module: sector-clock-form.form` -/
theorem ringOp_arcOp_sub (S T : tensorPow X k ⟶ tensorPow X k) :
    ringOp a' (arcOp z X X' h j (S - T)) =
      ringOp a' (arcOp z X X' h j S) - ringOp a' (arcOp z X X' h j T) :=
  map_sub (arcLin z a' X X' h j) S T

end CategoryTheory.Center
