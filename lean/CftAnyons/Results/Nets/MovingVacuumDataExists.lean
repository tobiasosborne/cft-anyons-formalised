/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.LocalRigidity
public import CftAnyons.Defs.MovingVacuum
public import CftAnyons.Defs.SpatialArcRepresentations
import CftAnyons.Results.Nets.PastedRepresentation
import CftAnyons.Results.Nets.ReferenceVacuumCopy
import CftAnyons.Results.Nets.TransitionGateRules
import CftAnyons.Results.Nets.TwoCopyBase
import CftAnyons.Results.Nets.TwoCopyFamily

/-! # Data of a moving vacuum exist

A net on the circle with the standing hypotheses has the data from which the moving vacuum is built.
The reference cuts are the 18 points `i / 18` with the radius `1 / 128`, and the schedule of radii
has the parameter `q = 18`. Covariant families of transitions on the line pass to the circle, since
the rotation by one turn is the identity. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family of unitaries on the line that is covariant under the rotations is the pullback of one
on the circle, with the same covariance. -/
private theorem exists_circle_family {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (hR : A.IsRotationCovariant R) {T : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
    (hT : ∀ u x η, T (x + u) ((R u : H →L[ℂ] H) η) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (T x η)) :
    ∃ T' : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H), (∀ x : ℝ, T' x = T x) ∧
      ∀ x (u : ℝ) η, T' (x + u) ((R u : H →L[ℂ] H) η) =
        HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (T' x η) := by
  have hper : Function.Periodic T 1 := fun x ↦ LinearIsometryEquiv.ext fun η ↦ by
    simpa [hR.map_one] using hT 1 x η
  refine ⟨hper.lift, hper.lift_coe, fun x u η ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with | H x =>
  exact hT u x η

private theorem nextCut_sub_eighteen (i : Fin 18) :
    nextCut (fun i : Fin 18 ↦ (i.val : ℝ) / 18) i - (i.val : ℝ) / 18 = 1 / 18 := by
  fin_cases i <;> norm_num [nextCut, Fin.val_add]

private theorem isCircleCuts_eighteen :
    IsCircleCuts (fun i : Fin 18 ↦ (i.val : ℝ) / 18) (fun _ ↦ 1 / 128) :=
  ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun i ↦ by linarith [nextCut_sub_eighteen i]⟩

private theorem cutRadius_eighteen_le (k : ℕ) : cutRadius 18 k ≤ 1 / 128 := by
  have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  exact one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith)

/-- A net with the standing hypotheses has data of a moving vacuum, with 18 reference cuts and the
parameter `q = 18`. `module: moving-vacuum-data-exists.exists` -/
theorem CircleNet.exists_movingVacuumData
    [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    (hadd : A.IsStronglyAdditive) (hHD : A.IsHaagDual) (hinner : A.IsInnerContinuous)
    (hrigid : A.HasLocalRigidity) (hspatial : A.HasSpatialArcRepresentations)
    (hsplit : A.HasSpatialSplit)
    (hT : A.HasTomitaAt (.ofTurnIoo (-(1 / 128)) (1 / 128) (by norm_num) (by norm_num)))
    (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) (hU : LocalImplementers A circleDiffeoGroup U)
    (hUc : IsProjectivelyContinuous U)
    (R : ℝ → unitary (H →L[ℂ] H)) (hR : A.IsRotationCovariant R) :
    ∃ D : MovingVacuumData A R, D.m = 18 ∧ D.q = 18 := by
  obtain ⟨W₀, hW₀⟩ := exists_twoCopyTransition A hHD hsplit hT U hU
  obtain ⟨-, W, -, -, -, hW, -, -, hWcov⟩ :=
    exists_twoCopyTransition_family A U hU hUc R hR W₀ hW₀
  obtain ⟨B, hB, hBcov⟩ := hsplit.exists_absorb_family hR
  let ρ (k : ℕ) : Ioc (0 : ℝ) (1 / 128) :=
    ⟨cutRadius 18 k, cutRadius_pos (by norm_num) k, cutRadius_eighteen_le k⟩
  choose W' hW' hW'cov using fun k ↦
    exists_circle_family hR (T := fun x ↦ W x (ρ k)) fun u x η ↦ hWcov u x (ρ k) η
  obtain ⟨S, hS, hScov⟩ := exists_circle_family hR hBcov
  let V (i : Fin 18) : H ≃ₗᵢ[ℂ] H ⊗̂ H := W ((i.val : ℝ) / 18) ⟨1 / 128, by norm_num⟩
  have hV (i : Fin 18) := hW ((i.val : ℝ) / 18) ⟨1 / 128, by norm_num⟩
  obtain ⟨π, hπ⟩ := CircleNet.exists_isPasted hadd hU (by norm_num) isCircleCuts_eighteen
    (W := V) hV
  obtain ⟨J, hJ, hJπ⟩ := hπ.exists_vacuum_isometry hadd hinner hrigid hspatial (by norm_num)
    isCircleCuts_eighteen hV
  exact ⟨{
    rotation := hR
    m := 18
    even := by decide
    ξ := fun i ↦ (i.val : ℝ) / 18
    r := fun _ ↦ 1 / 128
    ξ_zero := by simp
    isCircleCuts := isCircleCuts_eighteen
    q := 18
    q_pos := by norm_num
    le_gap := fun i ↦ by rw [nextCut_sub_eighteen i]; norm_num
    gap_lt := fun i ↦ by rw [nextCut_sub_eighteen i]; norm_num
    r_le := fun _ ↦ by norm_num
    jitter_add_radius_le := fun _ ↦ by norm_num [cutJitter, cutRadius]
    V := V
    isTransition_V := hV
    J := ⟨J.toLinearMap, J.norm_map_iff_adjoint_comp_self.2 hJ⟩
    isVacuumIntertwiner_J := ⟨π, hπ, hJπ⟩
    W := W'
    isTransition_W := fun k x _ _ ↦ by rw [hW']; exact hW x (ρ k)
    covariant_W := hW'cov
    S := S
    absorb := fun x a ha ↦ by rw [hS]; exact hB x a ha
    covariant_S := hScov }, rfl, rfl⟩

end CftAnyons
