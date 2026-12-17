/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorPower
public import CftAnyons.Defs.TraceFormCore
public import CftAnyons.Defs.UnitaryCentre
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Hilbert space of the punctured ring

For `z = (a, e)` in the centre and a pairing of `a` with `a'`, the states `a ⟶ Y^M` of the ring with
`M` cells are a finite-dimensional Hilbert space for the trace form. The space `RingSpace z a' Y M`
is a type synonym of the morphism space that carries `a'` as a parameter. So the morphism space gets
no norm, and instance search finds the norm of `RingSpace z a' Y M` from the pairing of `a` with
`a'`. The synonym unfolds to the morphism space. It does not stop a state for one dual from being
read as a state for another, and two pairings with the same `a'` give two norms on one type. All
instances come from `ExactPairing.traceFormCore`. Linear maps are given on the morphism space, and
`ringOp` reads them as bounded operators on the Hilbert space.

## Main definitions

* `CategoryTheory.Center.RingSpace`: the Hilbert space of the punctured ring.
* `CategoryTheory.Center.ringOp`: a linear map as a bounded operator on it.

## Main results

* `CategoryTheory.Center.ringOp_comp` and the lemmas around it: `ringOp` is a homomorphism of
  algebras.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- The states of the punctured ring with `M` cells, as a type synonym that carries the dual `a'`
whose pairing gives the inner product. `db: ring-hilbert-space` -/
def RingSpace (z : Center C) (_a' Y : C) (M : ℕ) : Type v := z.1 ⟶ tensorPow Y M

variable [DaggerCategory C] [IsUnitaryFusionCategory C]

section Instances

variable (z : Center C) (a' Y : C) (M : ℕ) [ExactPairing z.1 a']

/-- The norm of the trace form. `db: ring-hilbert-space` -/
noncomputable instance : NormedAddCommGroup (RingSpace z a' Y M) :=
  (traceFormCore (X := z.1) (tensorPow Y M) a').toNormedAddCommGroup

/-- The inner product of the trace form. `db: ring-hilbert-space` -/
noncomputable instance : InnerProductSpace ℂ (RingSpace z a' Y M) :=
  .ofCore (traceFormCore (X := z.1) (tensorPow Y M) a').toCore

instance : FiniteDimensional ℂ (RingSpace z a' Y M) :=
  inferInstanceAs (FiniteDimensional ℂ (z.1 ⟶ tensorPow Y M))

instance : CompleteSpace (RingSpace z a' Y M) := FiniteDimensional.completeSpace ℂ _

/-! The additive group and the scalar action are those of the morphism space. -/

example : (inferInstance : AddCommGroup (RingSpace z a' Y M)) =
    inferInstanceAs (AddCommGroup (z.1 ⟶ tensorPow Y M)) := rfl

example : (inferInstance : Module ℂ (RingSpace z a' Y M)) =
    inferInstanceAs (Module ℂ (z.1 ⟶ tensorPow Y M)) := rfl

end Instances

variable {z : Center C} (a' : C) [ExactPairing z.1 a'] {Y : C} {M : ℕ}

/-- The inner product of the Hilbert space of the ring is the trace form.
`db: ring-hilbert-space` -/
theorem ringSpace_inner (f g : RingSpace z a' Y M) :
    inner ℂ f g = traceForm (X := z.1) (Y := tensorPow Y M) a' f g := rfl

/-- A linear map on the states of the ring, as a bounded operator on the Hilbert space of the trace
form. `db: ring-operator` -/
noncomputable def ringOp (T : (z.1 ⟶ tensorPow Y M) →ₗ[ℂ] (z.1 ⟶ tensorPow Y M)) :
    RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M :=
  LinearMap.toContinuousLinearMap (E := RingSpace z a' Y M) (F' := RingSpace z a' Y M) T

variable (S T : (z.1 ⟶ tensorPow Y M) →ₗ[ℂ] (z.1 ⟶ tensorPow Y M))

/-- The bounded operator acts as the linear map. `db: ring-operator` -/
theorem ringOp_apply (f : z.1 ⟶ tensorPow Y M) : ringOp a' T f = T f := rfl

/-- `db: ring-operator` -/
@[simp] theorem ringOp_id : ringOp (z := z) (Y := Y) (M := M) a' LinearMap.id = 1 := rfl

/-- `db: ring-operator` -/
@[simp] theorem ringOp_one : ringOp (z := z) (Y := Y) (M := M) a' 1 = 1 := rfl

/-- `db: ring-operator` -/
@[simp] theorem ringOp_comp : ringOp a' (S ∘ₗ T) = ringOp a' S * ringOp a' T := rfl

/-- `db: ring-operator` -/
@[simp] theorem ringOp_mul : ringOp a' (S * T) = ringOp a' S * ringOp a' T := rfl

/-- `db: ring-operator` -/
@[simp] theorem ringOp_add : ringOp a' (S + T) = ringOp a' S + ringOp a' T := rfl

/-- `db: ring-operator` -/
@[simp] theorem ringOp_sub : ringOp a' (S - T) = ringOp a' S - ringOp a' T := rfl

/-- `db: ring-operator` -/
@[simp] theorem ringOp_smul (c : ℂ) : ringOp a' (c • T) = c • ringOp a' T := rfl

/-- `db: ring-operator` -/
@[simp] theorem ringOp_sum {ι : Type*} (s : Finset ι)
    (F : ι → (z.1 ⟶ tensorPow Y M) →ₗ[ℂ] (z.1 ⟶ tensorPow Y M)) :
    ringOp a' (∑ i ∈ s, F i) = ∑ i ∈ s, ringOp a' (F i) :=
  map_sum (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := RingSpace z a' Y M)
    (F' := RingSpace z a' Y M)) F s

/-- `db: ring-operator` -/
@[simp] theorem ringOp_pow (n : ℕ) : ringOp a' (T ^ n) = ringOp a' T ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ringOp_mul, ih]

/-- The powers of a linear automorphism as operators on the Hilbert space. `db: ring-operator` -/
@[simp] theorem ringOp_toLinearMap_pow
    (e : (z.1 ⟶ tensorPow Y M) ≃ₗ[ℂ] (z.1 ⟶ tensorPow Y M)) (n : ℕ) :
    ringOp a' (e ^ n).toLinearMap = ringOp a' e.toLinearMap ^ n := by
  rw [← ringOp_pow]
  exact congrArg (ringOp a') (map_pow (LinearEquiv.automorphismGroup.toLinearMapMonoidHom) e n)

/-- The integer powers of a linear automorphism that is unitary on the Hilbert space are its powers
in the unitary group. `db: ring-operator` -/
theorem coe_zpow_eq_ringOp {u : unitary (RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M)}
    {e : (z.1 ⟶ tensorPow Y M) ≃ₗ[ℂ] (z.1 ⟶ tensorPow Y M)}
    (hu : (u : RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M) = ringOp a' e.toLinearMap) (l : ℤ) :
    ((u ^ l : unitary (RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M)) :
      RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M) = ringOp a' (e ^ l).toLinearMap := by
  have hn (n : ℕ) : ((u ^ n : unitary (RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M)) :
      RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M) = ringOp a' (e ^ n).toLinearMap := by
    rw [SubmonoidClass.coe_pow, hu, ringOp_toLinearMap_pow]
  obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, hn]
  · refine left_inv_eq_right_inv (a := ringOp a' (e ^ n).toLinearMap) ?_ ?_
    · rw [← hn, ← Submonoid.coe_mul, zpow_neg, zpow_natCast, inv_mul_cancel, OneMemClass.coe_one]
    · change ringOp a' (e ^ n * e ^ (-n : ℤ)).toLinearMap = 1
      rw [zpow_neg, zpow_natCast, mul_inv_cancel]
      rfl

end CategoryTheory.Center
