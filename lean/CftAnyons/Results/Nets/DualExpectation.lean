/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex
import CftAnyons.Results.Fermion.EvenExpectations
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Finite index of the commutants

Let `N ⊆ M` be von Neumann algebras and let `m ∈ M` be a multiple of a co-isometry, `m m† = r`,
that intertwines `M` with `N`: every `x ∈ M` has a coefficient `y ∈ N` with `x m = m y` and
`x† m = m y†`. Then `T ↦ r⁻¹ m T m†` is a normal conditional expectation of the commutant of `N`
onto the commutant of `M`. If `m b = 1` for some `b ∈ N`, it satisfies the Pimsner-Popa inequality.

Inclusions of finite index compose, and the constants multiply (`IsNormalExpectation.comp`).

## Main results

* `CftAnyons.hasFiniteIndex_commutant`: the inclusion of the commutants has finite index.
* `CftAnyons.HasFiniteIndex.trans`: composition of inclusions of finite index.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let `N ⊆ M` be von Neumann algebras and `m ∈ M` with `m m† = r > 0`. If every `x ∈ M` has a
coefficient `y ∈ N` with `x m = m y` and `x† m = m y†`, and `m b = 1` for some `b ∈ N`, then the
inclusion of the commutants `M' ⊆ N'` has finite index. `module: dual-expectation.main` -/
theorem hasFiniteIndex_commutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (h : N ≤ M) {m : H →L[ℂ] H}
    (hm : m ∈ M) {r : ℝ} (hr : 0 < r) (hmm : m * star m = r • (1 : H →L[ℂ] H))
    (hb : ∀ x ∈ M, ∃ y ∈ N, x * m = m * y ∧ star x * m = m * star y)
    (h1 : ∃ b ∈ N, m * b = 1) :
    HasFiniteIndex M.commutant N.commutant := by
  obtain ⟨b, hbN, hmb⟩ := h1
  have hcm {T : H →L[ℂ] H} (hT : T ∈ M.commutant) : m * T = T * m :=
    VonNeumannAlgebra.mem_commutant_iff.1 hT m hm
  have hcs {T : H →L[ℂ] H} (hT : T ∈ M.commutant) : star m * T = T * star m :=
    VonNeumannAlgebra.mem_commutant_iff.1 hT _ (star_mem hm)
  have hmm' : m * star m = (r : ℂ) • (1 : H →L[ℂ] H) := by
    rw [hmm, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hreal (T : H →L[ℂ] H) : (r⁻¹ : ℂ) • T = (r⁻¹ : ℝ) • T := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; simp
  have hbs : star b * star m = 1 := by rw [← star_mul, hmb, star_one]
  refine ⟨fun T ↦ (r⁻¹ : ℂ) • (m * T * star m), ⟨fun T hT ↦ ?_, fun T hT ↦ ?_, fun S _ T _ ↦ ?_,
    fun z T _ ↦ ?_, fun T _ ↦ ?_, fun T _ hT ↦ ?_, fun T hT ↦ ?_, fun C hC T _ D hD ↦ ?_, ?_⟩,
    (r * (‖b‖ ^ 2 + 1))⁻¹, by positivity, fun T hT hT₀ ↦ ?_⟩
  · exact VonNeumannAlgebra.mem_commutant_iff.2 fun x hx ↦
      VonNeumannAlgebra.mem_commutant_iff.1 hT x (h hx)
  · refine M.commutant.smul_mem (VonNeumannAlgebra.mem_commutant_iff.2 fun x hx ↦ ?_) _
    obtain ⟨y, hy, h₁, h₂⟩ := hb x hx
    have h₃ : star m * x = y * star m := by simpa using congrArg star h₂
    calc x * (m * T * star m) = (x * m) * T * star m := by simp only [mul_assoc]
      _ = m * (y * T) * star m := by rw [h₁]; simp only [mul_assoc]
      _ = m * T * (star m * x) := by
        rw [VonNeumannAlgebra.mem_commutant_iff.1 hT y hy, h₃]; simp only [mul_assoc]
      _ = m * T * star m * x := by simp only [mul_assoc]
  · rw [mul_add, add_mul, smul_add]
  · rw [mul_smul_comm, smul_mul_assoc, smul_comm]
  · simp [mul_assoc]
  · rw [hreal]
    exact smul_nonneg (inv_nonneg.2 hr.le) (star_right_conjugate_nonneg hT m)
  · rw [hcm hT, mul_assoc, hmm', mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ hr', one_smul]
  · have : m * (C * T * D) * star m = C * (m * T * star m) * D := by
      calc m * (C * T * D) * star m = (m * C) * T * (D * star m) := by simp only [mul_assoc]
        _ = _ := by rw [hcm hC, ← hcs hD]; simp only [mul_assoc]
    rw [this, mul_smul_comm, smul_mul_assoc]
  · simpa only [smul_mul_assoc, id_eq] using (IsNormalOn.id _).mul ((r⁻¹ : ℂ) • m) (star m)
  · -- `T = m (b b† T) m†`, and `b b† T ≤ (‖b‖² + 1) T` as a product of commuting operators
    have hTb (y) (hy : y ∈ N) : y * T = T * y := VonNeumannAlgebra.mem_commutant_iff.1 hT y hy
    have h₁ : T = m * (b * star b * T) * star m := by
      calc T = (m * b) * T * (star b * star m) := by rw [hmb, hbs, one_mul, mul_one]
        _ = m * (b * (T * star b)) * star m := by simp only [mul_assoc]
        _ = _ := by rw [← hTb _ (star_mem hbN)]; simp only [mul_assoc]
    have hc : 0 ≤ (‖b‖ ^ 2 + 1) • (1 : H →L[ℂ] H) - b * star b := by
      rw [sub_nonneg, add_smul, one_smul, ← Algebra.algebraMap_eq_smul_one]
      exact (CStarAlgebra.mul_star_le_algebraMap_norm_sq b).trans
        (le_add_of_nonneg_right zero_le_one)
    have h₂ : b * star b * T ≤ (‖b‖ ^ 2 + 1) • T := by
      have := Commute.mul_nonneg hc hT₀ (by
        rw [commute_iff_eq, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
          mul_assoc, hTb _ (star_mem hbN), ← mul_assoc, hTb b hbN, mul_assoc])
      rwa [sub_mul, smul_mul_assoc, one_mul, sub_nonneg] at this
    have h₃ : T ≤ (‖b‖ ^ 2 + 1) • (m * T * star m) := by
      have := star_right_conjugate_le_conjugate h₂ m
      rwa [← h₁, mul_smul_comm, smul_mul_assoc] at this
    calc (r * (‖b‖ ^ 2 + 1))⁻¹ • T
        ≤ (r * (‖b‖ ^ 2 + 1))⁻¹ • (‖b‖ ^ 2 + 1) • (m * T * star m) :=
          smul_le_smul_of_nonneg_left h₃ (by positivity)
      _ = (r⁻¹ : ℂ) • (m * T * star m) := by
        rw [hreal, smul_smul]
        congr 1
        field_simp

/-! ### Composition -/

/-- If `N ⊆ P` and `P ⊆ M` have finite index, then `N ⊆ M` has finite index. The constants of the
Pimsner-Popa inequalities multiply. `module: dual-expectation.trans` -/
theorem HasFiniteIndex.trans {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N P M : VonNeumannAlgebra H} (h₁ : HasFiniteIndex N P)
    (h₂ : HasFiniteIndex P M) : HasFiniteIndex N M := by
  obtain ⟨E₂, hE₂, b, hb, hbE⟩ := h₁
  obtain ⟨E₁, hE₁, a, ha, haE⟩ := h₂
  obtain ⟨hE, h⟩ := hE₁.comp hE₂ hb.le haE hbE
  exact ⟨_, hE, a * b, mul_pos ha hb, h⟩

end CftAnyons
