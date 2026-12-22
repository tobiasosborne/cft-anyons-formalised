/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CovariantSector
public import CftAnyons.Defs.MovingSector
import CftAnyons.Results.Nets.SectorCellCopy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A covariant sector gives data of a moving sector

Module `sector-data-exist`. The rotations of a sector have a scalar as their full turn. Divided by a
character of the line they have period one. The reference isometry is that of the module
`sector-cell-copy` for the vacuum isometry of the data and the cell `0`, which is off infinity
because the reference cells are short. -/

@[expose] public section

open Set

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

/-! ### The rotations of period one -/

/-- The phase `e^{-2πi h t}`. -/
private noncomputable def phase (h t : ℝ) : ℂ := Complex.exp (2 * Real.pi * -(h * t) * Complex.I)

private theorem phase_add (h s t : ℝ) : phase h (s + t) = phase h s * phase h t := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem continuous_phase (h : ℝ) : Continuous (phase h) := by
  unfold phase
  fun_prop

private theorem phase_mul_star (h t : ℝ) : phase h t * star (phase h t) = 1 := by
  have hn : ‖phase h t‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * -(h * t))
    push_cast at this
    exact this
  rw [Complex.star_def, Complex.mul_conj', hn]
  simp

private theorem phase_mem_unitary (h t : ℝ) : phase h t ∈ unitary ℂ :=
  Unitary.mem_iff.2 ⟨by rw [mul_comm]; exact phase_mul_star h t, phase_mul_star h t⟩

/-- A one-parameter group of unitaries whose full turn is a scalar has period one after division by
a character, so it is defined on the circle. -/
private theorem CircleNet.IsCovariantSector.exists_periodic_rotation
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)}
    {X : K →L[ℂ] K} {spin : ℝ} (h : A.IsCovariantSector R π U X spin) :
    ∃ U' : UnitAddCircle → unitary (K →L[ℂ] K),
      (∀ x y, U' (x + y) = U' x * U' y) ∧
      (∀ η : K, Continuous fun x ↦ (U' x : K →L[ℂ] K) η) ∧
      ∀ t : ℝ, (U' t : K →L[ℂ] K) = phase spin t • (U t : K →L[ℂ] K) := by
  let V (t : ℝ) : unitary (K →L[ℂ] K) :=
    ⟨phase spin t • (U t : K →L[ℂ] K), Unitary.smul_mem_of_mem (phase_mem_unitary spin t) (U t).2⟩
  have hadd (s t : ℝ) : V (s + t) = V s * V t := by
    ext1
    change phase spin (s + t) • (U (s + t) : K →L[ℂ] K) =
      (phase spin s • (U s : K →L[ℂ] K)) * (phase spin t • (U t : K →L[ℂ] K))
    rw [h.map_add, phase_add, smul_mul_smul_comm, Submonoid.coe_mul]
  have hone : V 1 = 1 := by
    ext1
    change phase spin 1 • (U 1 : K →L[ℂ] K) = 1
    rw [h.turn, smul_smul, phase, ← Complex.exp_add]
    refine (congrArg (· • (1 : K →L[ℂ] K)) ?_).trans (one_smul ℂ _)
    rw [← Complex.exp_zero]
    congr 1
    push_cast
    ring
  refine ⟨Function.Periodic.lift (f := V) (c := 1) fun t ↦ by rw [hadd, hone, mul_one],
    fun x y ↦ ?_, fun η ↦ isQuotientMap_quotient_mk'.continuous_iff.2 ?_, fun _ ↦ rfl⟩
  · induction x using QuotientAddGroup.induction_on with | H x =>
    induction y using QuotientAddGroup.induction_on with | H y =>
    exact hadd x y
  · exact (continuous_phase spin).smul (h.continuous η)

/-! ### The data -/

/-- The cell `0` of the reference cuts, enlarged by the middles at its ends, misses infinity. -/
private theorem MovingVacuumData.infty_notMem_cell_zero (D : MovingVacuumData A R) :
    OnePoint.infty ∉ circleTurnPoint '' Icc (D.ξ 0 - D.r 0) (nextCut D.ξ 0 + D.r (0 + 1)) := by
  rintro ⟨t, ⟨ht₀, ht₁⟩, ht⟩
  have h₀ := D.r_le 0
  have h₁ := D.r_le (0 + 1)
  have hgap := D.gap_lt 0
  rw [D.ξ_zero] at ht₀ hgap
  rw [circleTurnPoint_eq_tan (k := 0) (by push_cast; linarith) (by push_cast; linarith)] at ht
  exact OnePoint.coe_ne_infty _ ht

/-- **Data of a moving sector.** Over the data of a moving vacuum for a strongly additive, inner
continuous and Haag dual net, a covariant sector with a real spin has data of a moving sector. Its
rotations are those of the sector up to the character of the spin. Its reference isometry is the
vacuum isometry with a unitary in slot `0`, after a unitary that trivialises the sector on every
proper arc that does not meet the open cell `0`. `module: sector-data-exist.exists` -/
theorem CircleNet.IsCovariantSector.exists_movingSectorData (hadd : A.IsStronglyAdditive)
    (hinner : A.IsInnerContinuous) (hHD : A.IsHaagDual) (D : MovingVacuumData A R)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)}
    {X : K →L[ℂ] K} {spin : ℝ} (h : A.IsCovariantSector R π U X spin) :
    ∃ (E : MovingSectorData D π) (u : unitary (H →L[ℂ] H)) (V : K ≃ₗᵢ[ℂ] H),
      (∀ t : ℝ, (U t : K →L[ℂ] K) =
        Complex.exp (2 * Real.pi * (spin * t) * Complex.I) • (E.rot t : K →L[ℂ] K)) ∧
      (∀ ξ, E.J ξ = HilbertTensorPow.place 0 (u : H →L[ℂ] H) (D.J (V ξ))) ∧
      ∀ I : ProperArc, (∀ t, 0 < t → t < nextCut D.ξ 0 → circleTurnPoint t ∉ I) →
        ∀ a ∈ A.algebras I, ∀ ξ, V (π I a ξ) = a (V ξ) := by
  obtain ⟨U', hU'add, hU'c, hU'⟩ := h.exists_periodic_rotation
  obtain ⟨π₀, hπ₀, hJ⟩ := D.isVacuumIntertwiner_J
  have hm : 2 ≤ D.m := by
    obtain ⟨j, hj⟩ := D.even
    have := NeZero.pos D.m
    omega
  obtain ⟨u, V, hV, hT⟩ := hπ₀.exists_cell_sector_isometry hadd hinner hHD hm D.isCircleCuts
    D.isTransition_V 0 D.infty_notMem_cell_zero hJ h.family h.localisable
  let T : unitary (HilbertTensorPow H D.m →L[ℂ] HilbertTensorPow H D.m) :=
    ⟨HilbertTensorPow.place 0 u, Unitary.map_mem (HilbertTensorPow.place 0) u.2⟩
  refine ⟨{
    rot := U'
    rot_add := hU'add
    continuous_rot := hU'c
    covariant_rot := fun t I a ha ↦ ?_
    J := (Unitary.linearIsometryEquiv T).toLinearIsometry.comp (D.J.comp V.toLinearIsometry)
    isNetIntertwiner_J := ⟨π₀, hπ₀, hT⟩ }, u, V, fun t ↦ ?_, fun _ ↦ rfl,
    fun I hI ↦ hV I fun t ht₀ ht₁ ↦ hI t ?_ ?_⟩
  · -- The character cancels in the covariance.
    rw [hU', star_smul, smul_mul_assoc, smul_mul_smul_comm, phase_mul_star, one_smul]
    exact h.covariant t I a ha
  · change _ = _ • (U' t : K →L[ℂ] K)
    rw [hU', smul_smul, phase, ← Complex.exp_add]
    refine ((congrArg (· • (U t : K →L[ℂ] K)) ?_).trans (one_smul ℂ _)).symm
    rw [← Complex.exp_zero]
    congr 1
    ring
  · rw [D.ξ_zero] at ht₀
    linarith [D.isCircleCuts.pos 0]
  · linarith [D.isCircleCuts.pos (0 + 1)]

end CftAnyons
