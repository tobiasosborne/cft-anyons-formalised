/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.LocalRigidity
public import CftAnyons.Defs.MovingVacuum
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.PastedRepresentation
import CftAnyons.Results.Nets.ReferenceVacuumCopy
import CftAnyons.Results.Nets.TransitionGateRules
import CftAnyons.Results.Nets.TwoCopyBase
import CftAnyons.Results.Nets.TwoCopyFamily

/-! # Data of a moving vacuum with equidistant reference cuts

For an even number `m ≥ 18` the points `i / m`, with one radius that is neither too small for the
first moves nor too large for the cells, are the reference cuts of data of a moving vacuum. The
schedule of radii has the parameter `q = m`. Covariant families of transitions on the line pass to
the circle, since the rotation by one turn is the identity. -/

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

/-- The gaps of equidistant cuts. -/
private theorem nextCut_equidistant {m : ℕ} [NeZero m] (i : Fin m) :
    nextCut (fun i : Fin m ↦ (i.val : ℝ) / m) i - (i.val : ℝ) / m = 1 / m := by
  have hm : (m : ℝ) ≠ 0 := NeZero.ne _
  simp only [nextCut]
  split_ifs with h
  · rw [Fin.val_add_one_of_lt' h]
    push_cast
    ring
  · have hi : (i.val : ℝ) + 1 = m := by exact_mod_cast (show i.val + 1 = m by omega)
    rw [sub_eq_iff_eq_add, ← add_div, add_comm (1 : ℝ), hi, div_self hm]
    simp

/-- A net with the standing hypotheses has data of a moving vacuum with an even number `m ≥ 18` of
equidistant reference cuts of one radius `r` and the parameter `q = m`. The lower bound on `r`
leaves room for the first moves. General part of `module: moving-vacuum-data-exists.exists`. -/
theorem CircleNet.exists_movingVacuumData_equidistant
    [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    (hadd : A.IsStronglyAdditive) (hHD : A.IsHaagDual)
    (hrigid : A.HasLocalRigidity) (hsplit : A.HasSpatialSplit)
    (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) (hU : LocalImplementers A circleDiffeoGroup U)
    (hUc : IsProjectivelyContinuous U)
    (R : ℝ → unitary (H →L[ℂ] H)) (hR : A.IsRotationCovariant R) {m : ℕ} (hm : Even m)
    (h18 : 18 ≤ m) {r : ℝ} (hr : 5 / 64 * (1 / m) ≤ r) (hr' : r < 1 / 2 * (1 / m))
    (hr₁ : r ≤ 1 / 128) :
    ∃ D : MovingVacuumData A R, D.m = m ∧ D.q = m ∧ (∀ i, D.ξ i = (i.val : ℝ) / m) ∧
      ∀ i, D.r i = r := by
  have : NeZero m := ⟨by omega⟩
  have hgap (i : Fin m) := nextCut_equidistant i
  have hm₀ : (0 : ℝ) < 1 / m := by positivity
  have hm₁ : (1 : ℝ) / m ≤ 1 / 18 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h18)
  have hr₀ : 0 < r := by linarith
  have hcuts : IsCircleCuts (fun i : Fin m ↦ (i.val : ℝ) / m) (fun _ ↦ r) :=
    ⟨fun _ ↦ hr₀, fun _ ↦ by linarith, fun i ↦ by linarith [hgap i]⟩
  have hradius (k : ℕ) : cutRadius m k ≤ 1 / 128 := by
    have h₁ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have h₂ : (18 : ℝ) ≤ m := by exact_mod_cast h18
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  obtain ⟨W₀, hW₀⟩ := exists_twoCopyTransition A hHD hsplit U hU
  obtain ⟨-, W, -, -, -, hW, -, -, hWcov⟩ :=
    exists_twoCopyTransition_family A U hU hUc R hR W₀ hW₀
  obtain ⟨B, hB, hBcov⟩ := hsplit.exists_absorb_family hR
  let ρ (k : ℕ) : Ioc (0 : ℝ) (1 / 128) :=
    ⟨cutRadius m k, cutRadius_pos (by omega) k, hradius k⟩
  choose W' hW' hW'cov using fun k ↦
    exists_circle_family hR (T := fun x ↦ W x (ρ k)) fun u x η ↦ hWcov u x (ρ k) η
  obtain ⟨S, hS, hScov⟩ := exists_circle_family hR hBcov
  let V (i : Fin m) : H ≃ₗᵢ[ℂ] H ⊗̂ H := W ((i.val : ℝ) / m) ⟨r, hr₀, hr₁⟩
  have hV (i : Fin m) := hW ((i.val : ℝ) / m) ⟨r, hr₀, hr₁⟩
  obtain ⟨π, hπ⟩ := CircleNet.exists_isPasted hadd hU (by omega) hcuts
    (W := V) hV
  obtain ⟨J, hJ, hJπ⟩ := hπ.exists_vacuum_isometry hadd (hadd.isInnerContinuous hR) hrigid hsplit hU
    (by omega) hcuts hV
  exact ⟨{
    rotation := hR
    m := m
    even := hm
    ξ := fun i ↦ (i.val : ℝ) / m
    r := fun _ ↦ r
    ξ_zero := by simp
    isCircleCuts := hcuts
    q := m
    q_pos := by omega
    le_gap := fun i ↦ (hgap i).ge
    gap_lt := fun i ↦ by rw [hgap i]; linarith
    r_le := fun _ ↦ by linarith
    jitter_add_radius_le := fun _ ↦ by
      have : cutJitter m 0 + cutRadius m 0 = 5 / 64 * (1 / m) := by
        simp only [cutJitter, cutRadius]
        field_simp
        norm_num
      exact this.trans_le hr
    V := V
    isTransition_V := hV
    J := ⟨J.toLinearMap, J.norm_map_iff_adjoint_comp_self.2 hJ⟩
    isVacuumIntertwiner_J := ⟨π, hπ, hJπ⟩
    W := W'
    isTransition_W := fun k x _ _ ↦ by rw [hW']; exact hW x (ρ k)
    covariant_W := hW'cov
    S := S
    absorb := fun x a ha ↦ by rw [hS]; exact hB x a ha
    covariant_S := hScov }, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

end CftAnyons
