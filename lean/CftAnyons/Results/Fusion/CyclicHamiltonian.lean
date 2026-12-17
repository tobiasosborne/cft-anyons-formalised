/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MomentumProjection
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! # A sum of rotated terms: rotation, momenta and the heat semigroup

For a unitary rotation `U` with `U ^ M = exp (2πi s₀)` this file gives the momentum projections, and
for a self-adjoint generator `D` the operators `exp (-t D) U ^ l`. The module states everything in
finite dimension. The proofs need only completeness.
-/

@[expose] public section

open NormedSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A sum over a ring of self-adjoint terms that the rotation permutes cyclically is self-adjoint
and commutes with the rotation. Unitarity of `U`, which the module assumes, is not needed.
The interface's `[FiniteDimensional ℂ H]` assumption can be dropped because `H` is complete.
`module: cyclic-hamiltonian.hamiltonian` -/
theorem isSelfAdjoint_sum_and_commute [CompleteSpace H] (U : H →L[ℂ] H) (M : ℕ) [NeZero M]
    (b : ZMod M → H →L[ℂ] H) (hb : ∀ j, IsSelfAdjoint (b j))
    (hU : ∀ j, b (j + 1) * U = U * b j) :
    IsSelfAdjoint (∑ j, b j) ∧ Commute (∑ j, b j) U := by
  refine ⟨isSelfAdjoint_sum _ fun j _ ↦ hb j, ?_⟩
  rw [commute_iff_eq, Finset.sum_mul, Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.addRight (1 : ZMod M))]
  exact Finset.sum_congr rfl fun j _ ↦ hU j

section Momenta

/-- Sums of the powers of a root of unity. -/
private theorem sum_exp_pow {M : ℕ} (hM : 0 < M) (n : ℤ) :
    ∑ r ∈ Finset.range M, Complex.exp (2 * Real.pi * Complex.I * n / M) ^ r =
      if (M : ℤ) ∣ n then (M : ℂ) else 0 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hone : Complex.exp (2 * Real.pi * Complex.I * n / M) = 1 ↔ (M : ℤ) ∣ n := by
    rw [Complex.exp_eq_one_iff]
    refine exists_congr fun a ↦ ?_
    rw [div_eq_iff hM', show (a * (2 * Real.pi * Complex.I) * M : ℂ) =
      2 * Real.pi * Complex.I * (M * a) by ring, mul_right_inj' Complex.two_pi_I_ne_zero]
    norm_cast
  split_ifs with h
  · simp [hone.2 h]
  · rw [geom_sum_eq (mt hone.1 h), ← Complex.exp_nat_mul, mul_div_cancel₀ _ hM',
      Complex.exp_eq_one_iff.2 ⟨n, by ring⟩, sub_self, zero_div]

variable {U : H →L[ℂ] H} {M : ℕ} {s : ℝ}

private theorem normalised_pow_eq_one (hM : 0 < M) {s₀ : ℝ}
    (hU : U ^ M = Complex.exp (2 * Real.pi * Complex.I * s₀) • 1) (m : ℤ) :
    (Complex.exp (-(2 * Real.pi * Complex.I * (s₀ + m : ℝ) / M)) • U) ^ M = 1 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [smul_pow, hU, smul_smul, ← Complex.exp_nat_mul, ← Complex.exp_add,
    Complex.exp_eq_one_iff.2 ⟨-m, by push_cast; field_simp; ring⟩, one_smul]

private theorem normalised_mul_momentumProj
    (h : (Complex.exp (-(2 * Real.pi * Complex.I * s / M)) • U) ^ M = 1) :
    (Complex.exp (-(2 * Real.pi * Complex.I * s / M)) • U) * momentumProj U M s =
      momentumProj U M s := by
  rw [momentumProj_eq_sum_pow, mul_smul_comm]
  congr 1
  rw [← sub_eq_zero, ← sub_one_mul, mul_geom_sum, h, sub_self]

private theorem mul_momentumProj
    (h : (Complex.exp (-(2 * Real.pi * Complex.I * s / M)) • U) ^ M = 1) :
    U * momentumProj U M s =
      Complex.exp (2 * Real.pi * Complex.I * s / M) • momentumProj U M s := by
  conv_rhs => rw [← normalised_mul_momentumProj h]
  rw [smul_mul_assoc, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

private theorem pow_mul_momentumProj
    (h : (Complex.exp (-(2 * Real.pi * Complex.I * s / M)) • U) ^ M = 1) (n : ℕ) :
    U ^ n * momentumProj U M s =
      Complex.exp (2 * Real.pi * Complex.I * s / M) ^ n • momentumProj U M s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, mul_momentumProj h, mul_smul_comm, ih, smul_smul, pow_succ']

private theorem isStarProjection_momentumProj [CompleteSpace H] (hM : 0 < M)
    (hU : U ∈ unitary (H →L[ℂ] H))
    (h : (Complex.exp (-(2 * Real.pi * Complex.I * s / M)) • U) ^ M = 1) :
    IsStarProjection (momentumProj U M s) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  set V := Complex.exp (-(2 * Real.pi * Complex.I * s / M)) • U with hV
  have hVV : star V * V = 1 := by
    have hunit : star (Complex.exp (-(2 * Real.pi * Complex.I * s / M))) *
        Complex.exp (-(2 * Real.pi * Complex.I * s / M)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, Complex.exp_eq_one_iff]
      exact ⟨0, by simp [Complex.conj_ofNat]; ring⟩
    rw [hV, star_smul, smul_mul_smul_comm, hunit, (Unitary.mem_iff.1 hU).1, one_smul]
  have hstar (n : ℕ) : star V ^ n * momentumProj U M s = momentumProj U M s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc]
      nth_rw 1 [← normalised_mul_momentumProj h]
      rw [← hV, ← mul_assoc (star V), hVV, one_mul, ih]
  have hself : star (momentumProj U M s) * momentumProj U M s = momentumProj U M s := by
    nth_rw 1 [momentumProj_eq_sum_pow]
    rw [star_smul, star_sum, smul_mul_assoc, Finset.sum_mul]
    simp only [star_pow, ← hV, hstar, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp [hM']
  have hsa : IsSelfAdjoint (momentumProj U M s) := by
    rw [← hself]
    exact .star_mul_self _
  exact ⟨by rw [IsIdempotentElem]; nth_rw 1 [← hsa.star_eq]; exact hself, hsa⟩

private theorem momentumProj_add_period (hM : 0 < M) :
    momentumProj U M (s + M) = momentumProj U M s := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [momentumProj]
  congr! 3 with l
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-l, by push_cast; field_simp; ring⟩

private theorem momentumProj_mul_momentumProj (hM : 0 < M) {s' : ℝ} {n : ℤ} (hn : s' - s = n)
    (hndvd : ¬ (M : ℤ) ∣ n)
    (h : (Complex.exp (-(2 * Real.pi * Complex.I * s' / M)) • U) ^ M = 1) :
    momentumProj U M s * momentumProj U M s' = 0 := by
  nth_rw 1 [momentumProj_eq_sum_pow]
  have hterm (l : ℕ) : (Complex.exp (-(2 * Real.pi * Complex.I * s / M)) • U) ^ l *
      momentumProj U M s' =
        Complex.exp (2 * Real.pi * Complex.I * n / M) ^ l • momentumProj U M s' := by
    rw [smul_pow, smul_mul_assoc, pow_mul_momentumProj h, smul_smul, ← mul_pow, ← Complex.exp_add]
    congr 3
    rw [show (n : ℂ) = s' - s by exact_mod_cast hn.symm]
    ring
  rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.sum_smul,
    sum_exp_pow hM, ite_eq_right hndvd, zero_smul, smul_zero]

private theorem sum_momentumProj (hM : 0 < M) (s : ℝ) :
    ∑ r ∈ Finset.range M, momentumProj U M (s + r) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hterm (l r : ℕ) : Complex.exp (-2 * Real.pi * Complex.I * (s + r : ℝ) * l / M) • U ^ l =
      Complex.exp (2 * Real.pi * Complex.I * (-l : ℤ) / M) ^ r •
        Complex.exp (-2 * Real.pi * Complex.I * s * l / M) • U ^ l := by
    rw [smul_smul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [momentumProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [hterm, ← Finset.sum_smul, sum_exp_pow hM]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hM) fun l hl hl0 ↦ ?_]
  · simp [hM']
  · rw [ite_eq_right, zero_smul]
    rw [dvd_neg, Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hl0) (Finset.mem_range.1 hl)

/-- The momentum projections of a unitary `U` with `U ^ M = exp (2πi s₀)`, for labels in `s₀ + ℤ`.
They are orthogonal projections, depend on the label modulo `M`, are eigenprojections of `U`, are
mutually orthogonal, sum to the identity over `M` consecutive labels, and commute with every
operator that commutes with `U`.
The interface's `[FiniteDimensional ℂ H]` assumption can be dropped because `H` is complete.
`module: cyclic-hamiltonian.momenta` -/
theorem momentumProj_spec [CompleteSpace H] (U : H →L[ℂ] H) (M : ℕ) (s₀ : ℝ) (hM : 0 < M)
    (hU : U ∈ unitary (H →L[ℂ] H))
    (hUM : U ^ M = Complex.exp (2 * Real.pi * Complex.I * s₀) • 1) :
    (∀ m : ℤ, IsStarProjection (momentumProj U M (s₀ + m)) ∧
      momentumProj U M (s₀ + m + M) = momentumProj U M (s₀ + m) ∧
      U * momentumProj U M (s₀ + m) =
        Complex.exp (2 * Real.pi * Complex.I * (s₀ + m) / M) • momentumProj U M (s₀ + m)) ∧
    (∀ m m' : ℤ, ¬ (M : ℤ) ∣ m - m' →
      momentumProj U M (s₀ + m) * momentumProj U M (s₀ + m') = 0) ∧
    (∀ m : ℤ, ∑ r ∈ Finset.range M, momentumProj U M (s₀ + m + r) = 1) ∧
    ∀ T : H →L[ℂ] H, Commute T U → ∀ s, Commute T (momentumProj U M s) := by
  have h := normalised_pow_eq_one hM hUM
  refine ⟨fun m ↦ ⟨isStarProjection_momentumProj hM hU (h m), momentumProj_add_period hM, ?_⟩,
    fun m m' hmm ↦ ?_, fun m ↦ sum_momentumProj hM _, fun T hT s ↦ hT.momentumProj_right M s⟩
  · simpa using mul_momentumProj (h m)
  · refine momentumProj_mul_momentumProj hM (n := m' - m) (by push_cast; ring) ?_ (h m')
    rwa [← dvd_neg, neg_sub]

end Momenta

section Heat

variable [CompleteSpace H]

private theorem isSelfAdjoint_neg_smul {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (t : ℝ) :
    IsSelfAdjoint ((-t : ℂ) • D) :=
  .smul (by simp [isSelfAdjoint_iff]) hD

private theorem coe_zpow_neg (U : unitary (H →L[ℂ] H)) (l : ℤ) :
    ((U ^ (-l) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
      star ((U ^ l : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  rw [zpow_neg, ← Unitary.star_eq_inv, Unitary.coe_star]

private theorem commute_coe_zpow {U : unitary (H →L[ℂ] H)} {D : H →L[ℂ] H} (hD : IsSelfAdjoint D)
    (hDU : Commute D (U : H →L[ℂ] H)) (l : ℤ) :
    Commute D ((U ^ l : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  have hn (n : ℕ) : Commute D ((U ^ (n : ℤ) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
    rw [zpow_natCast, SubmonoidClass.coe_pow]
    exact hDU.pow_right n
  obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
  · exact hn n
  · rw [coe_zpow_neg]
    simpa only [hD.star_eq] using (hn n).star_star

/-- The operators `A t l = exp (-t D) U ^ l`, for a unitary `U` and a self-adjoint `D` that
commutes with it, form a semigroup with involution, and `A t 0` is positive for every real `t`.
The interface's `[FiniteDimensional ℂ H]` assumption can be dropped because `H` is complete.
`module: cyclic-hamiltonian.semigroup` -/
theorem heat_rotation_semigroup (U : unitary (H →L[ℂ] H)) (D : H →L[ℂ] H) (hD : IsSelfAdjoint D)
    (hDU : Commute D (U : H →L[ℂ] H)) :
    let A : ℝ → ℤ → H →L[ℂ] H :=
      fun t l ↦ exp ((-t : ℂ) • D) * ((U ^ l : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
    A 0 0 = 1 ∧ (∀ t t' l l', A t l * A t' l' = A (t + t') (l + l')) ∧
      (∀ t l, star (A t l) = A t (-l)) ∧ (∀ t l, star (A t l) * A t l = A (2 * t) 0) ∧
      ∀ t, (A t 0).IsPositive := by
  intro A
  have hcomm (t : ℝ) (l : ℤ) : Commute (exp ((-t : ℂ) • D))
      ((U ^ l : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
    let := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
    exact ((commute_coe_zpow hD hDU l).smul_left _).exp_left
  have hmul (t t' : ℝ) (l l' : ℤ) : A t l * A t' l' = A (t + t') (l + l') := by
    let := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
    simp only [A]
    rw [mul_assoc, ← mul_assoc _ (exp _), ← (hcomm t' l).eq, mul_assoc, ← mul_assoc, zpow_add,
      Submonoid.coe_mul, ← exp_add_of_commute ((Commute.refl D).smul_left _ |>.smul_right _),
      ← add_smul]
    push_cast
    rw [neg_add]
  have hstar (t : ℝ) (l : ℤ) : star (A t l) = A t (-l) := by
    simp only [A]
    rw [star_mul, (isSelfAdjoint_neg_smul hD t).exp.star_eq, ← coe_zpow_neg, (hcomm t (-l)).eq]
  refine ⟨by simp [A], hmul, hstar, fun t l ↦ ?_, fun t ↦ ?_⟩
  · rw [hstar, hmul, neg_add_cancel, two_mul]
  · rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    simpa [A] using (isSelfAdjoint_neg_smul hD t).exp_nonneg

/-- The norm of `exp (-t D) U ^ l` for `t ≥ 0`, a unitary `U` and a self-adjoint `D` with least
spectral value `m`.
The interface's `[FiniteDimensional ℂ H]` assumption can be dropped because `H` is complete.
`module: cyclic-hamiltonian.norm` -/
theorem norm_heat_rotation (U : unitary (H →L[ℂ] H)) (D : H →L[ℂ] H) (hD : IsSelfAdjoint D)
    (m : ℝ) (hm : IsLeast (spectrum ℝ D) m) (t : ℝ) (ht : t ≥ 0) (l : ℤ) :
    ‖exp ((-t : ℂ) • D) * ((U ^ l : unitary (H →L[ℂ] H)) : H →L[ℂ] H)‖ = Real.exp (-t * m) := by
  have hcfc : exp ((-t : ℂ) • D) = cfc (fun x : ℝ ↦ Real.exp (-t * x)) D := by
    rw [cfc_comp_const_mul (-t) Real.exp D, CFC.real_exp_eq_normedSpace_exp (.smul (.all _) hD),
      ← Complex.ofReal_neg, Complex.coe_smul]
  rw [CStarRing.norm_mul_coe_unitary, hcfc]
  refine le_antisymm (norm_cfc_le (Real.exp_pos _).le fun x hx ↦ ?_) ?_
  · rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    nlinarith [hm.2 hx]
  · simpa using norm_apply_le_norm_cfc (fun x : ℝ ↦ Real.exp (-t * x)) D hm.1

/-- For a unitary `U` with `U ^ M = exp (2πi s₀)` and any operator `D`, a full turn multiplies
`exp (-t D) U ^ l` by `exp (2πi s₀)`, and on the momentum sector of `s` in `s₀ + ℤ` the rotation
acts by `exp (2πi s l / M)`.
The interface's `[FiniteDimensional ℂ H]` assumption can be dropped because `H` is complete.
`module: cyclic-hamiltonian.sectors` -/
theorem heat_rotation_sectors (U : unitary (H →L[ℂ] H)) (M : ℕ) (s₀ : ℝ) (hM : 0 < M)
    (hUM : (U : H →L[ℂ] H) ^ M = Complex.exp (2 * Real.pi * Complex.I * s₀) • 1)
    (D : H →L[ℂ] H) (t : ℝ) (l : ℤ) :
    exp ((-t : ℂ) • D) * ((U ^ (l + M) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
      Complex.exp (2 * Real.pi * Complex.I * s₀) •
        (exp ((-t : ℂ) • D) * ((U ^ l : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) ∧
    ∀ m : ℤ, exp ((-t : ℂ) • D) * ((U ^ l : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
        momentumProj U M (s₀ + m) =
      Complex.exp (2 * Real.pi * Complex.I * (s₀ + m) * l / M) •
        (exp ((-t : ℂ) • D) * momentumProj U M (s₀ + m)) := by
  refine ⟨?_, fun m ↦ ?_⟩
  · rw [zpow_add, zpow_natCast, Submonoid.coe_mul, SubmonoidClass.coe_pow, hUM]
    simp
  have hpow (n : ℕ) : ((U ^ (n : ℤ) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
      momentumProj U M (s₀ + m) =
        Complex.exp (2 * Real.pi * Complex.I * (s₀ + m) * n / M) • momentumProj U M (s₀ + m) := by
    rw [zpow_natCast, SubmonoidClass.coe_pow,
      pow_mul_momentumProj (normalised_pow_eq_one hM hUM m), ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  suffices h : ((U ^ l : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * momentumProj U M (s₀ + m) =
      Complex.exp (2 * Real.pi * Complex.I * (s₀ + m) * l / M) • momentumProj U M (s₀ + m) by
    rw [mul_assoc, h, mul_smul_comm]
  obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
  · simpa using hpow n
  · have h := congrArg (fun T ↦ Complex.exp (-(2 * Real.pi * Complex.I * (s₀ + m) * n / M)) •
      (((U ^ (-n : ℤ) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T)) (hpow n)
    simp only [mul_smul_comm, smul_smul, ← mul_assoc, ← Submonoid.coe_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, OneMemClass.coe_one, one_mul, ← Complex.exp_add,
      Complex.exp_zero, one_smul] at h
    rw [← h]
    congr 2
    push_cast
    ring

end Heat

end CftAnyons
