/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.PeriodicMajoranaRing
import CftAnyons.Defs.MajoranaRingModeSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Hamiltonian of the critical Majorana ring without a seam in modes

In a Fock representation of the modes the Hamiltonian of the ring with `4 r` sites and no seam is a
scalar plus the sum of the number operators of the modes, with the energies
`2 sin (2 π (m + β) / (4 r))` at `(β, m)`. The scalar is `tan (π / (8 r))` above the lowest energy
of the ring with the seam. After multiplication by `r / π` it converges to `1 / 8`, and the energy
of a mode converges to `m + β`.
-/

public section

open Complex Filter Finset Topology
open scoped ComplexConjugate

namespace CftAnyons

/-! ### The modes as roots of unity -/

/-- The primitive root of unity of order `4 r`. -/
private noncomputable def ringRoot (r : ℕ) : ℂ := exp (2 * Real.pi * I / (4 * r : ℕ))

/-- The momentum of a mode in units of `2 π / (4 r)`. -/
private def modeNumber {r : ℕ} (p : Fin 2 × Fin r) : ℕ :=
  if p.1 = 0 then p.2 else 2 * r - 1 - p.2

section modes

variable {r : ℕ}

private theorem modeNumber_lt (p : Fin 2 × Fin r) : modeNumber p < 2 * r := by
  have := p.2.2
  rw [modeNumber]
  split_ifs <;> omega

private theorem modeNumber_injective (r : ℕ) :
    Function.Injective (modeNumber : Fin 2 × Fin r → ℕ) := by
  rintro ⟨a, m⟩ ⟨b, m'⟩ h
  have := m.2
  have := m'.2
  fin_cases a <;> fin_cases b <;> simp [modeNumber, Fin.ext_iff] at h ⊢ <;> omega

/-- The momenta are `0, …, 2 r - 1`, each once. -/
private theorem sum_modeNumber (f : ℕ → ℂ) :
    ∑ p : Fin 2 × Fin r, f (modeNumber p) = ∑ j ∈ range (2 * r), f j := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, two_mul, sum_range_add,
    ← sum_range_reflect (fun j ↦ f (r + j))]
  simp only [modeNumber, ite_true, one_ne_zero, ite_false]
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range fun m ↦ f (2 * r - 1 - m)]
  refine congrArg _ (sum_congr rfl fun j hj ↦ congrArg f ?_)
  have := mem_range.mp hj
  omega

private theorem isPrimitiveRoot_ringRoot (hr : 0 < r) : IsPrimitiveRoot (ringRoot r) (4 * r) :=
  isPrimitiveRoot_exp _ (by omega)

private theorem ringRoot_pow_eq (k : ℕ) :
    ringRoot r ^ k = exp ((2 * Real.pi * k / (4 * r) : ℝ) * I) := by
  rw [ringRoot, ← exp_nat_mul]
  push_cast
  ring_nf

private theorem ringRoot_pow_two_mul (hr : 0 < r) : ringRoot r ^ (2 * r) = -1 := by
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [ringRoot_pow_eq, ← exp_pi_mul_I]
  congr 2
  push_cast
  field

private theorem conj_ringRoot_pow (hr : 0 < r) {k : ℕ} (hk : k ≤ 4 * r) :
    conj (ringRoot r ^ k) = ringRoot r ^ (4 * r - k) := by
  have h₁ : ringRoot r ^ k * conj (ringRoot r ^ k) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, ringRoot_pow_eq, norm_exp_ofReal_mul_I]
    simp
  have h₂ : ringRoot r ^ k * ringRoot r ^ (4 * r - k) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hk, (isPrimitiveRoot_ringRoot hr).pow_eq_one]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h₂) (h₁.trans h₂.symm)

private theorem sum_ringRoot_pow (hr : 0 < r) (k : ℕ) :
    ∑ x ∈ range (4 * r), (ringRoot r ^ k) ^ x = if 4 * r ∣ k then (4 * r : ℂ) else 0 := by
  split_ifs with h
  · simp [((isPrimitiveRoot_ringRoot hr).pow_eq_one_iff_dvd k).mpr h]
  · rw [geom_sum_eq (mt ((isPrimitiveRoot_ringRoot hr).pow_eq_one_iff_dvd k).mp h), ← pow_mul,
      mul_comm, pow_mul, (isPrimitiveRoot_ringRoot hr).pow_eq_one]
    simp

/-- The sum over the ring of a product of two neighbours. -/
private theorem sum_neighbour (hr : 0 < r) (a b a' b' : ℂ) (k l : ℕ) :
    ∑ x ∈ range (4 * r), (a * (ringRoot r ^ k) ^ x + b * (-1) ^ x) *
        (a' * (ringRoot r ^ l) ^ (x + 1) + b' * (-1) ^ (x + 1)) =
      a * a' * ringRoot r ^ l * (if 4 * r ∣ k + l then (4 * r : ℂ) else 0) -
        a * b' * (if 4 * r ∣ k + 2 * r then (4 * r : ℂ) else 0) +
        b * a' * ringRoot r ^ l * (if 4 * r ∣ 2 * r + l then (4 * r : ℂ) else 0) -
        b * b' * (if 4 * r ∣ 2 * r + 2 * r then (4 * r : ℂ) else 0) := by
  simp_rw [← sum_ringRoot_pow hr, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib,
    pow_add (ringRoot r), ringRoot_pow_two_mul hr]
  refine sum_congr rfl fun x _ ↦ ?_
  have h : (-1 : ℂ) ^ x * (-1) ^ x = 1 := by rw [← mul_pow]; simp
  linear_combination -(b * b') * h

private theorem not_dvd {n k : ℕ} (h₀ : 0 < k) (h : k < 2 * n) (hne : k ≠ n) : ¬ n ∣ k := by
  rintro ⟨t, rfl⟩
  have : t < 2 := Nat.lt_of_mul_lt_mul_left (a := n) (by linarith)
  interval_cases t <;> simp at h₀ hne

private theorem majoranaPeriodicSite_apply (hr : 0 < r) (x : ℕ) (p : Fin 2 × Fin r) :
    majoranaPeriodicSite r x p =
      ((if modeNumber p = 0 then √(1 / (4 * r)) else √(2 / (4 * r)) : ℝ) : ℂ) *
          (ringRoot r ^ (4 * r - modeNumber p)) ^ x +
        (if modeNumber p = 0 then -I * √(1 / (4 * r)) else 0) * (-1) ^ x := by
  have hlt := modeNumber_lt p
  obtain ⟨a, m⟩ := p
  have hm := m.2
  fin_cases a
  · simp only [Fin.zero_eta, modeNumber, ite_true] at hlt ⊢
    simp only [majoranaPeriodicSite, ite_true]
    split_ifs with h
    · rw [h, Nat.sub_zero, (isPrimitiveRoot_ringRoot hr).pow_eq_one, one_pow]
      ring
    · rw [zero_mul, add_zero, ← conj_ringRoot_pow hr (by omega), ← map_pow, ← pow_mul,
        ringRoot_pow_eq, ← exp_conj, map_mul, conj_ofReal, conj_I]
      congr 2
      push_cast
      ring
  · have h : 2 * r - 1 - (m : ℕ) ≠ 0 := by omega
    simp only [Fin.mk_one, modeNumber, one_ne_zero, ite_false, h, majoranaPeriodicSite]
    rw [zero_mul, add_zero, show 4 * r - (2 * r - 1 - (m : ℕ)) = 2 * r + (m + 1) by omega, pow_add,
      ringRoot_pow_two_mul hr, mul_pow, ← pow_mul, ringRoot_pow_eq]
    congr 3
    push_cast
    ring

private theorem conj_majoranaPeriodicSite_apply (hr : 0 < r) (x : ℕ) (p : Fin 2 × Fin r) :
    conj (majoranaPeriodicSite r x p) =
      ((if modeNumber p = 0 then √(1 / (4 * r)) else √(2 / (4 * r)) : ℝ) : ℂ) *
          (ringRoot r ^ modeNumber p) ^ x +
        (if modeNumber p = 0 then I * √(1 / (4 * r)) else 0) * (-1) ^ x := by
  have hlt := modeNumber_lt p
  rw [majoranaPeriodicSite_apply hr, ← conj_ringRoot_pow hr (by omega), map_add, map_mul, map_mul,
    map_pow, conj_conj, conj_ofReal, map_pow, map_neg, map_one, apply_ite conj]
  simp

/-- The first orthogonality relation of neighbours. -/
private theorem sum_site_mul_site (hr : 0 < r) (p q : Fin 2 × Fin r) (hpq : p ≠ q) :
    ∑ x ∈ range (4 * r), majoranaPeriodicSite r x p * majoranaPeriodicSite r (x + 1) q = 0 := by
  have hp := modeNumber_lt p
  have hq := modeNumber_lt q
  have hne : modeNumber p ≠ modeNumber q := fun h ↦ hpq (modeNumber_injective r h)
  simp_rw [majoranaPeriodicSite_apply hr]
  rw [sum_neighbour hr, ite_eq_right (not_dvd (by omega) (by omega) (by omega)),
    ite_eq_right (not_dvd (by omega) (by omega) (by omega)),
    ite_eq_right (not_dvd (by omega) (by omega) (by omega))]
  rcases (by omega : modeNumber p ≠ 0 ∨ modeNumber q ≠ 0) with h | h <;> simp [h]

/-- The second orthogonality relation of neighbours. -/
private theorem sum_site_mul_conj_site (hr : 0 < r) (p q : Fin 2 × Fin r) :
    ∑ x ∈ range (4 * r), majoranaPeriodicSite r x p * conj (majoranaPeriodicSite r (x + 1) q) =
      if p = q then 2 * ringRoot r ^ modeNumber p - (if modeNumber p = 0 then 2 else 0) else 0 := by
  have hp := modeNumber_lt p
  have hq := modeNumber_lt q
  simp_rw [conj_majoranaPeriodicSite_apply hr, majoranaPeriodicSite_apply hr]
  rw [sum_neighbour hr,
    ite_eq_right
      (not_dvd (by omega) (by omega) (by omega) : ¬ 4 * r ∣ 4 * r - modeNumber p + 2 * r),
    ite_eq_right (not_dvd (by omega) (by omega) (by omega) : ¬ 4 * r ∣ 2 * r + modeNumber q),
    ite_eq_left (show 4 * r ∣ 2 * r + 2 * r from ⟨1, by ring⟩)]
  obtain rfl | hpq := eq_or_ne p q
  · rw [Nat.sub_add_cancel (by omega), ite_eq_left dvd_rfl, ite_eq_left rfl]
    by_cases h : modeNumber p = 0
    · simp only [h, ite_true, pow_zero]
      linear_combination (4 * r * (√(1 / (4 * r)) : ℂ) * √(1 / (4 * r))) * I_mul_I
    · have hs : (√(2 / (4 * r)) : ℂ) * √(2 / (4 * r)) * (4 * r) = 2 := by
        have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
        push_cast
        field
      simp only [h, ite_false]
      linear_combination ringRoot r ^ modeNumber p * hs
  · have hne : modeNumber p ≠ modeNumber q := fun h ↦ hpq (modeNumber_injective r h)
    rw [ite_eq_right (not_dvd (by omega) (by omega) (by omega)), ite_eq_right hpq]
    rcases (by omega : modeNumber p ≠ 0 ∨ modeNumber q ≠ 0) with h | h <;> simp [h]

private theorem two_mul_sin_eq (hr : 0 < r) (p : Fin 2 × Fin r) :
    (2 * ringRoot r ^ modeNumber p - (if modeNumber p = 0 then 2 else 0)).im =
      2 * Real.sin (2 * Real.pi * (p.2 + p.1) / (4 * r)) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h : (2 * ringRoot r ^ modeNumber p - (if modeNumber p = 0 then 2 else 0)).im =
      2 * Real.sin (2 * Real.pi * modeNumber p / (4 * r)) := by
    have h₂ (z : ℂ) : (2 * z).im = 2 * z.im := by simp
    rw [ringRoot_pow_eq, sub_im, h₂, exp_ofReal_mul_I_im]
    split_ifs <;> simp
  rw [h]
  obtain ⟨a, m⟩ := p
  have hm := m.2
  fin_cases a
  · simp [modeNumber]
  · simp only [Fin.mk_one, modeNumber, one_ne_zero, ite_false, Nat.cast_one]
    rw [← Real.sin_pi_sub, Nat.sub_sub, Nat.cast_sub (by omega)]
    congr 2
    push_cast
    field

/-- The sum of the phases of the modes of positive energy. -/
private theorem sum_ringRoot_modeNumber (hr : 0 < r) :
    ∑ p : Fin 2 × Fin r, (2 * ringRoot r ^ modeNumber p - (if modeNumber p = 0 then 2 else 0)) =
      (2 * (Real.cos (Real.pi / (4 * r)) / Real.sin (Real.pi / (4 * r))) : ℝ) * I := by
  rw [sum_modeNumber fun j ↦ 2 * ringRoot r ^ j - if j = 0 then 2 else 0, sum_sub_distrib,
    sum_ite_eq' _ 0, ite_eq_left (mem_range.mpr (by omega)), ← mul_sum]
  have hne : ringRoot r - 1 ≠ 0 :=
    sub_ne_zero.mpr ((isPrimitiveRoot_ringRoot hr).ne_one (by omega))
  have h := geom_sum_mul (ringRoot r) (2 * r)
  rw [ringRoot_pow_two_mul hr] at h
  set α : ℝ := Real.pi / (4 * r) with hα
  have hsin : (Real.sin α : ℂ) ≠ 0 := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    refine ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [hα, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hω : ringRoot r = 2 * (Real.cos α : ℂ) ^ 2 - 1 + 2 * Real.sin α * Real.cos α * I := by
    have h₁ := ringRoot_pow_eq (r := r) 1
    rw [pow_one, show 2 * Real.pi * (1 : ℕ) / (4 * r) = 2 * α by rw [hα]; push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_two_mul, Real.sin_two_mul] at h₁
    rw [h₁]
    push_cast
    ring
  have hsq : (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  refine mul_right_cancel₀ hne (mul_right_cancel₀ hsin ?_)
  have hq := div_mul_cancel₀ (Real.cos α : ℂ) hsin
  rw [sub_mul, mul_assoc 2, h, hω]
  simp only [ofReal_mul, ofReal_div, ofReal_ofNat]
  linear_combination (-4 * Real.sin α * Real.cos α ^ 2 : ℂ) * I_mul_I - 4 * Real.cos α * I * hsq -
    2 * I * (2 * (Real.cos α : ℂ) ^ 2 - 2 + 2 * Real.sin α * Real.cos α * I) * hq

end modes

/-! ### The Hamiltonian -/

/-- In a Fock representation of its modes the Hamiltonian of the ring with `4 r` sites and no seam
is a scalar plus the sum of the number operators of the modes, times the energies
`2 sin (2 π (m + β) / (4 r))`. The scalar is `tan (π / (8 r))` above the lowest energy of the ring
with the seam. `module: periodic-ring-energy.hamiltonian` -/
theorem majoranaRingHamiltonian_periodic_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {r : ℕ}
    {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) :
    majoranaRingHamiltonian (4 * r) (fun x ↦ c (majoranaPeriodicSite r x)) =
      ((majoranaRingGroundEnergy (4 * r) + Real.tan (Real.pi / (8 * r)) : ℝ) : ℂ) • 1 +
        ∑ p : Fin 2 × Fin r, (2 * Real.sin (2 * Real.pi * (p.2 + p.1) / (4 * r)) : ℂ) •
          (fieldCreation c (EuclideanSpace.single p 1) *
            fieldAnnihilation c (EuclideanSpace.single p 1)) := by
  obtain rfl | hr := r.eq_zero_or_pos
  · simp [majoranaRingHamiltonian, majoranaRingGroundEnergy]
  have htan : Real.tan (Real.pi / (8 * r)) = 1 / Real.sin (Real.pi / (4 * r)) -
      Real.cos (Real.pi / (4 * r)) / Real.sin (Real.pi / (4 * r)) := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h₀ : 0 < Real.pi / (8 * r) := by positivity
    have h₁ : Real.pi / (8 * r) < Real.pi / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hs := (Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith)).ne'
    have hc := (Real.cos_pos_of_mem_Ioo ⟨by linarith, h₁⟩).ne'
    rw [show Real.pi / (4 * r) = 2 * (Real.pi / (8 * r)) by ring, Real.sin_two_mul,
      Real.cos_two_mul, Real.tan_eq_sin_div_cos, ← sub_div, div_eq_div_iff hc (by positivity)]
    linear_combination 2 * Real.cos (Real.pi / (8 * r)) *
      Real.sin_sq_add_cos_sq (Real.pi / (8 * r))
  rw [majoranaRingHamiltonian_eq_of_modes hc.mul_self (sum_site_mul_site hr)
    (sum_site_mul_conj_site hr), sum_ringRoot_modeNumber hr]
  simp_rw [two_mul_sin_eq hr, majoranaRingGroundEnergy, htan]
  congr 2
  · rw [map_mul, conj_ofReal, conj_I]
    push_cast
    linear_combination (Complex.cos (Real.pi / (4 * r)) / Complex.sin (Real.pi / (4 * r))) * I_mul_I
  · push_cast
    rfl

/-! ### The energies in units of the rotation -/

/-- The energy `tan (π / (8 r))` of the ring without a seam above that of the ring with the seam is
at least `1 / 8` in units of the rotation, and it converges to `1 / 8`.
`module: periodic-ring-energy.ground` -/
theorem periodicGroundEnergy_bounds :
    (∀ r : ℕ, 0 < r → 1 / 8 ≤ r / Real.pi * Real.tan (Real.pi / (8 * r))) ∧
      Tendsto (fun r : ℕ ↦ r / Real.pi * Real.tan (Real.pi / (8 * r))) atTop (𝓝 (1 / 8)) := by
  have hπ := Real.pi_pos
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h : Real.pi / (8 * r) ≤ Real.tan (Real.pi / (8 * r)) := by
      refine Real.le_tan (by positivity) ?_
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    calc (1 / 8 : ℝ) = r / Real.pi * (Real.pi / (8 * r)) := by field
      _ ≤ _ := by gcongr
  · have hd : HasDerivAt Real.tan 1 0 := by simpa using Real.hasDerivAt_tan (x := 0) (by simp)
    have h₀ : Tendsto (fun r : ℕ ↦ Real.pi / (8 * r)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_gt_atTop 0).mono fun r hr ↦ ?_⟩
      · exact tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      · have : (0 : ℝ) < r := by exact_mod_cast hr
        exact (by positivity : (0 : ℝ) < Real.pi / (8 * r)).ne'
    have h := (hd.tendsto_slope.comp h₀).const_mul (1 / 8)
    rw [mul_one] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
    have : (0 : ℝ) < r := by exact_mod_cast hr
    simp only [Function.comp_apply, slope_def_field, Real.tan_zero, sub_zero]
    field

/-- The rescaled energy `r / π * 2 sin (2 π m / (4 r))` lies between `2 / π * m` and `m` for
`m ≤ r`, and it converges to `m`. `module: periodic-ring-energy.bounds` -/
theorem periodicRingEnergy_bounds :
    (∀ r m : ℕ, m ≤ r → 2 / Real.pi * m ≤
        r / Real.pi * (2 * Real.sin (2 * Real.pi * m / (4 * r))) ∧
      r / Real.pi * (2 * Real.sin (2 * Real.pi * m / (4 * r))) ≤ m) ∧
    ∀ m : ℕ, Tendsto (fun r : ℕ ↦ r / Real.pi * (2 * Real.sin (2 * Real.pi * m / (4 * r)))) atTop
      (𝓝 (m : ℝ)) := by
  have hπ := Real.pi_pos
  refine ⟨fun r m hm ↦ ?_, fun m ↦ ?_⟩
  · obtain rfl | hr := r.eq_zero_or_pos
    · obtain rfl := Nat.le_zero.mp hm
      simp
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hm' : (m : ℝ) ≤ r := by exact_mod_cast hm
    set y : ℝ := 2 * Real.pi * m / (4 * r) with hy
    have hy₀ : 0 ≤ y := by positivity
    have hy₁ : y ≤ Real.pi / 2 := by
      rw [hy, div_le_iff₀ (by positivity)]
      nlinarith
    have hM : (m : ℝ) = r / Real.pi * (2 * y) := by
      rw [hy]
      field
    constructor
    · calc 2 / Real.pi * (m : ℝ) = r / Real.pi * (2 * (2 / Real.pi * y)) := by rw [hM]; ring
        _ ≤ _ := by gcongr; exact Real.mul_le_sin hy₀ hy₁
    · rw [hM]
      gcongr
      exact Real.sin_le hy₀
  · have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * m / 2 * t)) (Real.pi * m / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.pi * m / 2)).sin
    have h₀ : Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat,
        (eventually_gt_atTop 0).mono fun r hr ↦ inv_ne_zero (by exact_mod_cast hr.ne')⟩
    have h := (hd.tendsto_slope.comp h₀).const_mul (2 / Real.pi)
    rw [show 2 / Real.pi * (Real.pi * m / 2) = m by field] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
    have : (0 : ℝ) < r := by exact_mod_cast hr
    simp only [Function.comp_apply, slope_def_field, mul_zero, Real.sin_zero, sub_zero]
    rw [show 2 * Real.pi * m / (4 * r) = Real.pi * m / 2 * (r : ℝ)⁻¹ by field]
    field

end CftAnyons
