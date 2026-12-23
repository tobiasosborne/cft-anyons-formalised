/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Finite index of the commutants

Let `N ⊆ M` be von Neumann algebras and let `m ∈ M` be a multiple of a co-isometry, `m m† = r`,
that intertwines `M` with `N`: every `x ∈ M` has a coefficient `y ∈ N` with `x m = m y` and
`x† m = m y†`. Then `T ↦ r⁻¹ m T m†` is a normal conditional expectation of the commutant of `N`
onto the commutant of `M`. If `m b = 1` for some `b ∈ N`, it satisfies the Pimsner-Popa inequality.

Inclusions of finite index compose, and the constants multiply. A normal expectation is a
contraction by the Schwarz inequality, so the composition is again normal.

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

/-- The difference rule for an expectation. -/
private theorem IsNormalExpectation.map_sub {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {x y : H →L[ℂ] H} (hx : x ∈ M)
    (hy : y ∈ M) : E (x - y) = E x - E y := by
  have h := hE.map_add (x - y) (sub_mem hx hy) y hy
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- The Schwarz inequality for a conditional expectation. -/
private theorem IsNormalExpectation.star_mul_self_le {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {x : H →L[ℂ] H} (hx : x ∈ M) :
    star (E x) * E x ≤ E (star x * x) := by
  have hd := hE.mem x hx
  have hdM := hE.le hd
  have h := hE.nonneg _ (mul_mem (star_mem (sub_mem hx hdM)) (sub_mem hx hdM))
    (star_mul_self_nonneg (x - E x))
  have hr : E (star x * E x) = star (E x) * E x := by
    simpa [hE.map_star x hx] using hE.bimodule 1 (one_mem N) _ (star_mem hx) _ hd
  have hl : E (star (E x) * x) = star (E x) * E x := by
    simpa using hE.bimodule _ (star_mem hd) x hx 1 (one_mem N)
  rw [star_sub, sub_mul, mul_sub, mul_sub,
    hE.map_sub (sub_mem (mul_mem (star_mem hx) hx) (mul_mem (star_mem hx) hdM))
      (sub_mem (mul_mem (star_mem hdM) hx) (mul_mem (star_mem hdM) hdM)),
    hE.map_sub (mul_mem (star_mem hx) hx) (mul_mem (star_mem hx) hdM),
    hE.map_sub (mul_mem (star_mem hdM) hx) (mul_mem (star_mem hdM) hdM), hr, hl,
    hE.of_mem _ (mul_mem (star_mem hd) hd), sub_self, sub_zero] at h
  exact sub_nonneg.1 h

/-- A conditional expectation is a contraction. -/
private theorem IsNormalExpectation.norm_map_le {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {x : H →L[ℂ] H} (hx : x ∈ M) :
    ‖E x‖ ≤ ‖x‖ := by
  have hx₂ := mul_mem (star_mem hx) hx
  have h1 : algebraMap ℝ (H →L[ℂ] H) (‖x‖ ^ 2) = ((‖x‖ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  have hc : ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) ∈ N := N.smul_mem (one_mem N) _
  have h : E (star x * x) ≤ algebraMap ℝ (H →L[ℂ] H) (‖x‖ ^ 2) := by
    have := hE.nonneg _ (sub_mem (hE.le hc) hx₂)
      (sub_nonneg.2 (h1 ▸ CStarAlgebra.star_mul_le_algebraMap_norm_sq x))
    rwa [hE.map_sub (hE.le hc) hx₂, hE.of_mem _ hc, sub_nonneg, ← h1] at this
  have := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (star_mul_self_nonneg _)).2
    ((hE.star_mul_self_le hx).trans h)
  rw [CStarRing.norm_star_mul_self, ← sq] at this
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- If `N ⊆ P` and `P ⊆ M` have finite index, then `N ⊆ M` has finite index. The constants of the
Pimsner-Popa inequalities multiply. `module: dual-expectation.trans` -/
theorem HasFiniteIndex.trans {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N P M : VonNeumannAlgebra H} (h₁ : HasFiniteIndex N P)
    (h₂ : HasFiniteIndex P M) : HasFiniteIndex N M := by
  obtain ⟨E₂, hE₂, b, hb, hbE⟩ := h₁
  obtain ⟨E₁, hE₁, a, ha, haE⟩ := h₂
  have hm {x : H →L[ℂ] H} (hx : x ∈ M) := hE₁.mem x hx
  refine ⟨fun x ↦ E₂ (E₁ x), ⟨hE₂.le.trans hE₁.le, fun x hx ↦ hE₂.mem _ (hm hx),
    fun x hx y hy ↦ ?_, fun z x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx hx₀ ↦ hE₂.nonneg _ (hm hx) (hE₁.nonneg x hx hx₀), fun d hd ↦ ?_,
    fun d hd x hx d' hd' ↦ ?_, ?_⟩, b * a, mul_pos hb ha, fun x hx hx₀ ↦ ?_⟩
  · rw [hE₁.map_add x hx y hy, hE₂.map_add _ (hm hx) _ (hm hy)]
  · rw [hE₁.map_smul z x hx, hE₂.map_smul z _ (hm hx)]
  · rw [hE₁.map_star x hx, hE₂.map_star _ (hm hx)]
  · rw [hE₁.of_mem d (hE₂.le hd), hE₂.of_mem d hd]
  · rw [hE₁.bimodule d (hE₂.le hd) x hx d' (hE₂.le hd'), hE₂.bimodule d hd _ (hm hx) d' hd']
  · exact hE₂.normal.comp hE₁.normal fun r ↦
      ⟨r, fun x hx hr ↦ ⟨hm hx, (hE₁.norm_map_le hx).trans hr⟩⟩
  · rw [mul_smul]
    exact (smul_le_smul_of_nonneg_left (haE x hx hx₀) hb.le).trans
      (hbE _ (hm hx) (hE₁.nonneg x hx hx₀))

end CftAnyons
