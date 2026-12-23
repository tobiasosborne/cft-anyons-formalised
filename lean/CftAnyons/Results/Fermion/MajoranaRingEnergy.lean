/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaRing
import CftAnyons.Defs.MajoranaRingModeSum
import CftAnyons.ForMathlib.AntiperiodicRoots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Hamiltonian of the critical Majorana ring in modes

In a Fock representation of the modes the Hamiltonian of the ring with `4 r` sites is its lowest
energy plus the sum of the number operators of the modes, with the energies
`2 sin (2 π (m + 1/2) / (4 r))`. After multiplication by `r / π` the energy of a mode is close to
`m + 1/2`.
-/

public section

open Complex Filter Finset Topology
open scoped ComplexConjugate

namespace CftAnyons

section

variable {r : ℕ}

private theorem majoranaSite_apply (r x : ℕ) (p : Fin 2 × Fin r) :
    majoranaSite r x p = (√(2 / (4 * r)) : ℂ) * antiperiodicRoot r p ^ x := by
  rw [antiperiodicRoot_pow_eq, majoranaSite]

/-- The sine sum of the ground energy. -/
private theorem two_mul_sum_sin (hr : 0 < r) :
    2 * ∑ m : Fin r, Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r)) =
      1 / Real.sin (Real.pi / (4 * r)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set α : ℝ := Real.pi / (4 * r) with hα
  have h₀ : 0 < Real.sin α := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [hα, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have h (m : ℕ) : 2 * Real.sin α * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r)) =
      Real.cos (2 * m * α) - Real.cos (2 * (m + 1 : ℕ) * α) := by
    rw [Real.cos_sub_cos, show (2 * m * α + 2 * (m + 1 : ℕ) * α) / 2 =
      2 * Real.pi * (m + 1 / 2) / (4 * r) by rw [hα]; push_cast; ring,
      show (2 * m * α - 2 * (m + 1 : ℕ) * α) / 2 = -α by push_cast; ring, Real.sin_neg]
    ring
  rw [Fin.sum_univ_eq_sum_range fun m : ℕ ↦ Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r)),
    eq_div_iff h₀.ne', mul_right_comm, mul_sum]
  simp_rw [h]
  rw [sum_range_sub', show 2 * (r : ℝ) * α = Real.pi / 2 by rw [hα]; field]
  simp

end

/-- In a Fock representation of its modes the Hamiltonian of the ring with `4 r` sites is its lowest
energy plus the sum of the number operators of the modes, times the energies
`2 sin (2 π (m + 1/2) / (4 r))`. `module: majorana-ring-energy.hamiltonian` -/
theorem majoranaRingHamiltonian_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {r : ℕ} {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hr : 0 < r)
    (hc : IsFockRep c Ω) :
    majoranaRingHamiltonian (4 * r) (fun x ↦ c (majoranaSite r x)) =
      (majoranaRingGroundEnergy (4 * r) : ℂ) • 1 +
        ∑ p : Fin 2 × Fin r, (2 * Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) : ℂ) •
          (fieldCreation c (EuclideanSpace.single p 1) *
            fieldAnnihilation c (EuclideanSpace.single p 1)) := by
  have hs : (√(2 / (4 * r)) : ℂ) * √(2 / (4 * r)) * (4 * r) = 2 := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    field
  have h₁ (p q : Fin 2 × Fin r) : ∑ x ∈ range (4 * r),
      majoranaSite r x p * majoranaSite r (x + 1) q = 0 := by
    have h (s a b w : ℂ) : s * a * (s * (b * w)) = s * s * w * (a * b) := by ring
    simp_rw [majoranaSite_apply, pow_succ, h, ← mul_sum, sum_antiperiodicRoot_pow_mul, mul_zero]
  have h₂ (p q : Fin 2 × Fin r) : ∑ x ∈ range (4 * r),
      majoranaSite r x p * conj (majoranaSite r (x + 1) q) =
        if p = q then 2 * conj (antiperiodicRoot r p) else 0 := by
    have h (s a b w : ℂ) : s * a * (s * (b * w)) = s * s * w * (a * b) := by ring
    simp_rw [majoranaSite_apply, map_mul, map_pow, conj_ofReal, pow_succ, h, ← mul_sum,
      sum_antiperiodicRoot_pow_mul_conj]
    split_ifs with hpq
    · rw [hpq]
      linear_combination conj (antiperiodicRoot r q) * hs
    · simp
  have hI (p : Fin 2 × Fin r) : (2 * conj (antiperiodicRoot r p)).im =
      2 * Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) := by
    simp [antiperiodicRoot_im]
  have hsum : ∑ p, 2 * conj (antiperiodicRoot r p) =
      2 * (1 / Real.sin (Real.pi / (4 * r)) : ℝ) * I := by
    rw [← two_mul_sum_sin hr, Fintype.sum_prod_type_right]
    push_cast
    rw [mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    have h := sub_conj (antiperiodicRoot r (0, m))
    rw [antiperiodicRoot_im] at h
    rw [Fin.sum_univ_two, antiperiodicRoot_one]
    push_cast at h
    simp only [map_neg, conj_conj]
    linear_combination -2 * h
  rw [majoranaRingHamiltonian_eq_of_modes hc.mul_self (fun p q _ ↦ h₁ p q) h₂, hsum]
  simp_rw [hI, majoranaRingGroundEnergy]
  congr 2
  · simp only [map_mul, conj_ofReal, conj_I, map_ofNat]
    push_cast
    linear_combination (Complex.sin (Real.pi / (4 * r)))⁻¹ * I_mul_I
  · push_cast
    rfl

/-- The rescaled energy `r / π * 2 sin (2 π (m + 1/2) / (4 r))` of a mode lies between
`2 / π * (m + 1/2)` and `m + 1/2`, and it converges to `m + 1/2` with an error of order `r ^ (-2)`.
`module: majorana-ring-energy.bounds` -/
theorem majoranaRingEnergy_bounds {r m : ℕ} (hm : m < r) :
    2 / Real.pi * (m + 1 / 2) ≤
        r / Real.pi * (2 * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r))) ∧
      r / Real.pi * (2 * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r))) ≤ m + 1 / 2 ∧
      (m + 1 / 2 : ℝ) - r / Real.pi * (2 * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r))) ≤
        Real.pi ^ 2 * (m + 1 / 2) ^ 3 / (24 * r ^ 2) := by
  have hm' : (m : ℝ) + 1 ≤ r := by exact_mod_cast hm
  have hr : (0 : ℝ) < r := by exact_mod_cast hm.pos
  have hπ := Real.pi_pos
  set y : ℝ := 2 * Real.pi * (m + 1 / 2) / (4 * r) with hy
  have hy₀ : 0 ≤ y := by positivity
  have hy₁ : y ≤ Real.pi / 2 := by
    rw [hy, div_le_iff₀ (by positivity)]
    nlinarith
  have hM : (m : ℝ) + 1 / 2 = r / Real.pi * (2 * y) := by
    rw [hy]
    field
  have hk : 0 ≤ r / Real.pi := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc 2 / Real.pi * ((m : ℝ) + 1 / 2) = r / Real.pi * (2 * (2 / Real.pi * y)) := by rw [hM]; ring
      _ ≤ _ := by gcongr; exact Real.mul_le_sin hy₀ hy₁
  · rw [hM]
    gcongr
    exact Real.sin_le hy₀
  · calc (m + 1 / 2 : ℝ) - r / Real.pi * (2 * Real.sin y)
        = r / Real.pi * (2 * (y - Real.sin y)) := by rw [hM]; ring
      _ ≤ r / Real.pi * (2 * (y ^ 3 / 6)) := by
        gcongr
        linarith [Real.sin_ge_sub_cube hy₀]
      _ = _ := by
        rw [hy]
        field

/-- The energy of a mode of the ring converges to the energy of the mode of the branch. -/
theorem tendsto_majoranaRingEnergy (m : ℕ) :
    Tendsto (fun r : ℕ ↦ r / Real.pi * (2 * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r)))) atTop
      (𝓝 (m + 1 / 2 : ℝ)) := by
  have h : Tendsto (fun r : ℕ ↦ (m + 1 / 2 : ℝ) - Real.pi ^ 2 * (m + 1 / 2) ^ 3 / (24 * r ^ 2))
      atTop (𝓝 (m + 1 / 2 - 0 : ℝ)) := by
    refine .const_sub _ (Tendsto.const_div_atTop ?_ _)
    exact ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop m] with r hr
  · linarith [(majoranaRingEnergy_bounds hr).2.2]
  · exact (majoranaRingEnergy_bounds hr).2.1

end CftAnyons
