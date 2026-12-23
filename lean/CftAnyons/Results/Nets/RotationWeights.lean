/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.StripUnitary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CftAnyons.ForMathlib.HilbertBasisDiagonal
import CftAnyons.ForMathlib.PeriodicFourierUniqueness
import CftAnyons.ForMathlib.PeriodicUnitaryEigenbasis
import CftAnyons.Results.Nets.MajoranaHeat

/-!
# The weight spaces of the rotations and the heat of the conformal Hamiltonian

Module `rotation-weights`. Let `U` be a strongly continuous unitary representation of the Möbius
group with positive rotation energy. The integral of `exp (-inθ) U(R(θ)) ξ` over a turn lies in the
weight space of `n`, so it vanishes for `n < 0`, and the weight spaces with `n ≥ 0` span a dense
subspace. If the rotations have trace-class heat and the weight space of `0` is the line of a unit
vector `Ω`, then the operator with the value `exp (-n)` on the weight space of `n` is a heat for `Ω`
and the rotations.

## Main results

* `CftAnyons.integral_inner_mobiusRot_eq_zero`: the negative frequencies vanish.
* `CftAnyons.topologicalClosure_iSup_rotationWeightSpace`: the weight spaces are total.
* `CftAnyons.exists_heat_of_rotationWeightSpace`: the heat.
-/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : PSL →* unitary (H →L[ℂ] H)}

private theorem apply_mobiusRot_add (α θ : ℝ) (ξ : H) :
    (U (mobiusRot (α + θ)) : H →L[ℂ] H) ξ =
      (U (mobiusRot α) : H →L[ℂ] H) ((U (mobiusRot θ) : H →L[ℂ] H) ξ) := by
  rw [mobiusRot_add, map_mul]
  rfl

private theorem continuous_exp_smul_mobiusRot
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (n : ℤ) (ξ : H) :
    Continuous fun θ : ℝ ↦ Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) •
      (U (mobiusRot θ) : H →L[ℂ] H) ξ :=
  Continuous.smul (by fun_prop) ((hc ξ).comp continuous_mobiusRot)

/-- The Fourier coefficient of `n` of an orbit of the rotations lies in the weight space of `n`. -/
private theorem integral_mem_rotationWeightSpace
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (n : ℤ) (ξ : H) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) •
      (U (mobiusRot θ) : H →L[ℂ] H) ξ ∈ rotationWeightSpace U n := by
  refine mem_rotationWeightSpace.mpr fun α ↦ ?_
  let F : ℝ → H := fun θ ↦ Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) •
    (U (mobiusRot θ) : H →L[ℂ] H) ξ
  have hF : Continuous F := continuous_exp_smul_mobiusRot hc n ξ
  have hper : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
    simp only [F, mobiusRot_periodic θ]
    congr 1
    exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨-n, by push_cast; ring⟩
  have hshift (θ : ℝ) : (U (mobiusRot α) : H →L[ℂ] H) (F θ) =
      Complex.exp ((n : ℂ) * (α : ℂ) * Complex.I) • F (α + θ) := by
    simp only [F]
    rw [map_smul, ← apply_mobiusRot_add, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  change (U (mobiusRot α) : H →L[ℂ] H) (∫ θ in (0 : ℝ)..2 * Real.pi, F θ) =
    Complex.exp ((n : ℂ) * (α : ℂ) * Complex.I) • ∫ θ in (0 : ℝ)..2 * Real.pi, F θ
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hF.intervalIntegrable _ _)]
  simp_rw [hshift]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_add_left, add_zero,
    hper.intervalIntegral_add_eq α 0, zero_add]

private theorem integral_exp_mul_inner_eq
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (n : ℤ) (ξ η : H) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) *
      ⟪η, (U (mobiusRot θ) : H →L[ℂ] H) ξ⟫_ℂ =
    ⟪η, ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) •
      (U (mobiusRot θ) : H →L[ℂ] H) ξ⟫_ℂ := by
  have h := (innerSL ℂ η).intervalIntegral_comp_comm
    ((continuous_exp_smul_mobiusRot hc n ξ).intervalIntegrable (μ := MeasureTheory.volume) 0
      (2 * Real.pi))
  simpa only [innerSL_apply_apply, inner_smul_right] using h

/-- Under positive rotation energy the matrix coefficients of the rotations have no negative
frequencies. `module: rotation-weights.negative` -/
theorem integral_inner_mobiusRot_eq_zero
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    {n : ℤ} (hn : n < 0) (ξ η : H) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) *
      inner ℂ η ((U (mobiusRot θ) : H →L[ℂ] H) ξ) = 0 := by
  rw [integral_exp_mul_inner_eq hc,
    hU n hn _ (mem_rotationWeightSpace.mp (integral_mem_rotationWeightSpace hc n ξ)),
    inner_zero_right]

/-- Under positive rotation energy the weight spaces of the rotations with nonnegative weight span a
dense subspace. `module: rotation-weights.dense` -/
theorem topologicalClosure_iSup_rotationWeightSpace
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U) :
    (⨆ n : ℕ, rotationWeightSpace U n).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro η hη
  have hper : Function.Periodic (fun θ ↦ ⟪η, (U (mobiusRot θ) : H →L[ℂ] H) η⟫_ℂ) (2 * Real.pi) :=
    fun θ ↦ by simp only [mobiusRot_periodic θ]
  have h := hper.eq_zero_of_integral_exp_mul_eq_zero
    (continuous_const.inner ((hc η).comp continuous_mobiusRot)) fun n ↦ by
      rcases lt_or_ge n 0 with hn | hn
      · exact integral_inner_mobiusRot_eq_zero hc hU hn η η
      · lift n to ℕ using hn
        rw [integral_exp_mul_inner_eq hc]
        exact (Submodule.mem_orthogonal' _ η).mp hη _
          (Submodule.mem_iSup_of_mem n (integral_mem_rotationWeightSpace hc n η))
  have h0 : mobiusRot 0 = 1 := by simpa using mobiusRot_add 0 0
  simpa [h0] using congr($h 0)

/-- Weight spaces of different weights are orthogonal. -/
private theorem inner_eq_zero_of_mem_rotationWeightSpace {m n : ℤ} (hmn : m ≠ n) {ξ η : H}
    (hξ : ξ ∈ rotationWeightSpace U m) (hη : η ∈ rotationWeightSpace U n) : ⟪ξ, η⟫_ℂ = 0 := by
  have hd : ((n : ℂ) - m) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn.symm)
  have h := ContinuousLinearMap.inner_map_map_of_mem_unitary
    (U (mobiusRot (Real.pi / (n - m)))).2 ξ η
  rw [mem_rotationWeightSpace.mp hξ, mem_rotationWeightSpace.mp hη, inner_smul_left,
    inner_smul_right, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add] at h
  have he : (starRingEnd ℂ) ((m : ℂ) * ((Real.pi / (n - m) : ℝ) : ℂ) * Complex.I) +
      (n : ℂ) * ((Real.pi / (n - m) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    push_cast
    field_simp
    ring
  rw [he, Complex.exp_pi_mul_I, neg_one_mul, neg_eq_self] at h
  exact h

/-- An orthonormal family of weight vectors has a finite partition function if the rotations have
trace-class heat. -/
private theorem summable_exp_of_mem_rotationWeightSpace (ht : HasTraceClassRotationHeat U)
    {ι : Type*} {b : ι → H} (hb : Orthonormal ℂ b) {k : ι → ℕ}
    (hk : ∀ i, b i ∈ rotationWeightSpace U (k i)) {t : ℝ} (h0 : 0 < t) :
    Summable fun i ↦ Real.exp (-(t * k i)) := by
  have := ht.finiteDimensional
  have hli (n : ℕ) : LinearIndependent ℂ fun i : {i // k i = n} ↦
      (⟨b i, by simpa only [i.2] using hk i⟩ : rotationWeightSpace U n) :=
    .of_comp (rotationWeightSpace U n).subtype
      (hb.comp _ Subtype.val_injective).linearIndependent
  have hfin (n : ℕ) : Finite {i // k i = n} := (hli n).finite
  rw [← (Equiv.sigmaFiberEquiv k).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ (Real.exp_pos _).le).mpr ⟨fun n ↦ .of_finite,
    (ht.summable t h0).of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
      fun n ↦ ?_⟩
  have := Fintype.ofFinite {i // k i = n}
  have hi (i : {i // k i = n}) :
      Real.exp (-(t * k (Equiv.sigmaFiberEquiv k ⟨n, i⟩))) = Real.exp (-(t * n)) := by
    simp [Equiv.sigmaFiberEquiv, i.2]
  rw [tsum_congr hi, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  gcongr
  exact (hli n).fintype_card_le_finrank

/-- Let the rotations have positive energy and trace-class heat, and let the weight space of `0` be
the line of the unit vector `Ω`. Then there is an operator `X` with the value `exp (-n)` on the
weight space of every `n`. It is a heat for `Ω` and the rotations by `x` turns, and the rotation
through `t` is the strip unitary of `X` at `t`. `module: rotation-weights.heat` -/
theorem exists_heat_of_rotationWeightSpace
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    (ht : HasTraceClassRotationHeat U) {Ω : H} (hΩ : ‖Ω‖ = 1)
    (h₀ : rotationWeightSpace U 0 = Submodule.span ℂ {Ω}) :
    ∃ X : H →L[ℂ] H,
      (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace U n, X ξ = (Real.exp (-n) : ℂ) • ξ) ∧
      NetDynamics Ω (fun x ↦ U (mobiusRot (2 * Real.pi * x))) X ∧
      ∀ t : ℝ, (U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t := by
  have hΩ0 : Ω ∈ rotationWeightSpace U 0 := h₀ ▸ Submodule.mem_span_singleton_self Ω
  obtain ⟨ι, b, o, m, ho, hm⟩ := exists_hilbertBasis_of_periodic_unitary
    (U := fun x ↦ U (mobiusRot (2 * Real.pi * x)))
    (fun x y ↦ by rw [mul_add, mobiusRot_add, map_mul])
    (by rw [mul_one, mobiusRot_two_pi, map_one])
    (fun ξ ↦ (hc ξ).comp (continuous_mobiusRot.comp (by fun_prop))) hΩ
    fun x ↦ by simpa using mem_rotationWeightSpace.mp hΩ0 (2 * Real.pi * x)
  have hmem (i : ι) : b i ∈ rotationWeightSpace U (m i) := mem_rotationWeightSpace.mpr fun θ ↦ by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h := hm i (θ / (2 * Real.pi))
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h
    rw [h]
    congr 2
    push_cast
    field_simp
  have hpos (i : ι) : 0 ≤ m i := not_lt.mp fun h ↦
    b.orthonormal.ne_zero i (hU _ h _ (mem_rotationWeightSpace.mp (hmem i)))
  lift m to ι → ℕ using hpos
  change ∀ i, b i ∈ rotationWeightSpace U (m i : ℤ) at hmem
  have hzero (i : ι) : (m i : ℝ) = 0 ↔ i = o := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h1 := hmem i
      rw [Nat.cast_eq_zero.mp h, Nat.cast_zero, h₀, ← ho] at h1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
      by_contra hio
      have h2 : ⟪b i, c • b o⟫_ℂ = 0 := by rw [inner_smul_right, b.orthonormal.2 hio, mul_zero]
      rw [hc] at h2
      exact b.orthonormal.ne_zero i (inner_self_eq_zero.mp h2)
    · rintro rfl
      by_contra h
      have h1 := inner_eq_zero_of_mem_rotationWeightSpace (n := 0) (by exact_mod_cast h)
        (hmem i) (ho ▸ hΩ0)
      exact b.orthonormal.ne_zero i (inner_self_eq_zero.mp h1)
  obtain ⟨X, hX, hnet, hstrip⟩ := exists_heat_of_hilbertBasis b o (fun i ↦ (m i : ℝ))
    (fun i ↦ Nat.cast_nonneg _) hzero
    (fun t h0 ↦ summable_exp_of_mem_rotationWeightSpace ht b.orthonormal hmem h0)
    (fun t ↦ U (mobiusRot t)) fun t i ↦ by
      rw [mem_rotationWeightSpace.mp (hmem i) t]
      congr 2
      push_cast
      ring
  refine ⟨X, fun n ξ hξ ↦ b.repr.injective ?_, ho ▸ hnet, hstrip⟩
  ext i
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_smul_right,
    b.inner_apply_of_apply_eq_smul hX]
  rcases eq_or_ne (m i) n with h | h
  · rw [h]
  · rw [inner_eq_zero_of_mem_rotationWeightSpace (by exact_mod_cast h) (hmem i) hξ, mul_zero,
      mul_zero]

end CftAnyons
