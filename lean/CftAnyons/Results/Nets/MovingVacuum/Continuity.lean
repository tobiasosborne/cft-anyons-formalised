/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingSector
import CftAnyons.ForMathlib.StrongConvergenceSpan
import CftAnyons.Results.Nets.MovingVacuum.Gates
import CftAnyons.Results.Nets.MovingVacuum.Moves
import CftAnyons.Results.Nets.TensorSlotExtension
import CftAnyons.Results.Nets.TransitionGateRules

/-! # The gates of all stages are covariant and strongly continuous

For every configuration of the cuts the gates of all stages commute with the rotations, if the
configuration is rotated too, and they are strongly continuous in the configuration. No source is
involved, so both statements pass to the moving sector of every representation. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

namespace MovingVacuumData

variable (D : MovingVacuumData A R)

/-! ### Covariance -/

/-- Rotating all cuts is rotating every copy after the gates of all stages.
Auxiliary to `module: moving-vacuum.covariant`. -/
theorem cutGates_covariant (u : ℝ) (k : ℕ) (x : Fin (cutCount D.m k) → UnitAddCircle)
    (ζ : HilbertTensorPow H D.m) :
    D.cutGates k (fun i ↦ x i + u) ζ =
      HilbertTensorPow.map _ (R u : H →L[ℂ] H) (D.cutGates k x ζ) := by
  induction k with
  | zero =>
    have h : D.rotation.onCircle (x (0 : Fin D.m) + u) =
        R u * D.rotation.onCircle (x (0 : Fin D.m)) := by
      rw [add_comm, D.rotation.onCircle_add, D.rotation.onCircle_coe]
    refine (D.cutGates_zero_apply _ _).trans
      (Eq.trans ?_ (congrArg _ (D.cutGates_zero_apply x ζ).symm))
    simp only [add_sub_add_right_eq_sub, h, Submonoid.coe_mul, HilbertTensorPow.map_mul,
      mul_apply_eq_comp]
    rfl
  | succ k ih =>
    refine (D.cutGates_succ_apply k _ _).trans
      (Eq.trans ?_ (congrArg _ (D.cutGates_succ_apply k x ζ).symm))
    have h₁ := moveGates_mul_map (R u) (fun i η ↦ D.covariant_W k (x (evenLabel i)) u η)
      fun i η ↦ D.covariant_W (k + 1) (x (evenLabel i)) u η
    have h₂ := map_fillSlots (evenLabel (n := cutCount D.m k)) A.vacuum_norm (D.rotation.vacuum u)
    have h₃ := insertGates_mul_map (R u) (fun i η ↦ D.covariant_S (x (oddLabel i)) u η)
      fun i η ↦ D.covariant_W (k + 1) (x (oddLabel i)) u η
    have e₁ (w) := congrArg (fun T : HilbertTensorPow H _ →L[ℂ] _ ↦ T w) h₁
    have e₂ (w) := congrArg (fun T : HilbertTensorPow H _ →L[ℂ] _ ↦ T w) h₂
    have e₃ (w) := congrArg (fun T : HilbertTensorPow H _ →L[ℂ] _ ↦ T w) h₃
    refine Eq.trans (congrArg _ (congrArg _ (congrArg _ (ih (x ∘ evenLabel))))) ?_
    refine Eq.trans (congrArg _ (congrArg _ (e₁ _))) ?_
    exact (congrArg _ (e₂ _).symm).trans (e₃ _)

/-! ### Continuity -/

private theorem continuous_cutGates_zero (ζ : HilbertTensorPow H D.m) :
    Continuous fun x : Fin D.m → UnitAddCircle ↦ D.cutGates 0 x ζ := by
  have h₀ (i : Fin D.m) : Continuous fun x : Fin D.m → UnitAddCircle ↦ x i := continuous_apply i
  have hV (i : Fin D.m) (z : H ⊗̂ H) : Continuous fun x : Fin D.m → UnitAddCircle ↦
      (transitionGate (D.V i) (D.W 0 (x i - x 0))).val z := by
    have hφ : Continuous fun x : Fin D.m → UnitAddCircle ↦ ((0 : UnitAddCircle), x i - x 0) :=
      continuous_const.prodMk ((h₀ i).sub (h₀ 0))
    have h := (CircleNet.continuous_gate D.rotation (D.covariant_W 0) (D.covariant_W 0)
      (D.W 0 0 ((D.V i).symm z))).comp hφ
    simpa only [Function.comp_def, transitionGate_apply, LinearIsometryEquiv.symm_apply_apply]
      using h
  exact continuous_unitary_apply (U := fun x : Fin D.m → UnitAddCircle ↦
    ⟨HilbertTensorPow.map D.m (D.rotation.onCircle (x 0) : H →L[ℂ] H),
      map_mem_unitary (D.rotation.onCircle (x 0)).2⟩)
    (fun w ↦ continuous_map (fun ζ ↦ (D.rotation.continuous_onCircle ζ).comp (h₀ 0)) w)
    (continuous_moveGates D.two_le_m hV ζ)

private theorem continuous_cutGates_succ (k : ℕ) (ζ : HilbertTensorPow H D.m)
    (ih : Continuous fun x ↦ D.cutGates k x ζ) :
    Continuous fun z : Fin (2 * cutCount D.m k) → UnitAddCircle ↦ D.cutGates (k + 1) z ζ := by
  have hl (f : Fin (cutCount D.m k) ↪ Fin (2 * cutCount D.m k)) (i : Fin (cutCount D.m k)) :
      Continuous fun z : Fin (2 * cutCount D.m k) → UnitAddCircle ↦ (z (f i), z (f i)) :=
    (continuous_apply _).prodMk (continuous_apply _)
  have h₀ : Continuous fun z : Fin (2 * cutCount D.m k) → UnitAddCircle ↦
      D.cutGates k (z ∘ evenLabel) ζ :=
    ih.comp (continuous_pi fun i ↦ continuous_apply (evenLabel i))
  have h₁ : Continuous fun z : Fin (2 * cutCount D.m k) → UnitAddCircle ↦
      (moveGates (fun i ↦ D.W k (z (evenLabel i))) fun i ↦ D.W (k + 1) (z (evenLabel i))).val
        (D.cutGates k (z ∘ evenLabel) ζ) :=
    continuous_unitary_apply (continuous_moveGates (D.two_le_cutCount k) fun i w ↦
      (CircleNet.continuous_gate D.rotation (D.covariant_W k) (D.covariant_W (k + 1)) w).comp
        (hl evenLabel i)) h₀
  have h₂ (w) : Continuous fun z : Fin (2 * cutCount D.m k) → UnitAddCircle ↦
      (insertGates (fun i ↦ D.S (z (oddLabel i))) fun i ↦ D.W (k + 1) (z (oddLabel i))).val w := by
    simp only [insertGates_val]
    exact continuous_prod_gates (fun i ↦ evenLabel_ne_oddLabel i i) (fun i w ↦
      (CircleNet.continuous_gate D.rotation D.covariant_S (D.covariant_W (k + 1)) w).comp
        (hl oddLabel i)) _ w
  exact continuous_unitary_apply h₂
    ((fillSlots evenLabel A.vacuum A.vacuum_norm).continuous.comp h₁)

/-- The gates of all stages, applied to a continuous family of vectors, are continuous in the
configuration, for every stage. Auxiliary to `module: moving-vacuum.continuous`. -/
theorem continuous_cutGates (k : ℕ)
    {v : (Fin (cutCount D.m k) → UnitAddCircle) → HilbertTensorPow H D.m} (hv : Continuous v) :
    Continuous fun x ↦ D.cutGates k x (v x) := by
  have h (ζ) : Continuous fun x ↦ D.cutGates k x ζ := by
    clear hv v
    induction k with
    | zero => exact D.continuous_cutGates_zero ζ
    | succ k ih => exact D.continuous_cutGates_succ k ζ ih
  exact ContinuousLinearMap.continuous_apply_of_norm_le_one
    (fun x ↦ (D.cutGates k x).norm_toContinuousLinearMap_le) h hv

end MovingVacuumData

end CftAnyons
