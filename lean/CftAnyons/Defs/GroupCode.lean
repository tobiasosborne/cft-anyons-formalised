/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.NeutralRing
public import CftAnyons.Defs.UnitWord

/-!
# The group code map

Every group of `t` sites carries a spin and a register, encoded by copies of the unit in `Y^t`. The
group code map embeds the spin words in the neutral ring, with fixed amplitudes on the registers.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory CftAnyons

namespace CategoryTheory.Center

/-- The group code map: the spin word `w` goes to `∑ l, χ l • ⨂_p g (w p, l p)`, a sum over the
register configurations `l`, read on the ring of `n * t` sites. `db: group-code-map` -/
def groupCode {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {t n d : ℕ} [NeZero n] {Λ : Type*} [Fintype Λ]
    (g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)) (χ : (ZMod n → Λ) → ℂ) :
    SpinWords n d →L[ℂ] NeutralRing C Y (n * t) :=
  LinearMap.toContinuousLinearMap (F' := NeutralRing C Y (n * t))
    ((EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.constr ℂ fun w ↦
      (∑ l : ZMod n → Λ, χ l • (unitWord g n (fun i ↦
        (w (ZMod.finEquiv n i), l (ZMod.finEquiv n i))) ≫ (blockPowerIso Y t n).hom :
          𝟙_ C ⟶ tensorPow Y (n * t)) : NeutralRing C Y (n * t)))

end CategoryTheory.Center
