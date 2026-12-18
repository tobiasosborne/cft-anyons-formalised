/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PrincipalRoot
public import CftAnyons.ForMathlib.CfcFiniteSpectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The principal root of a unitary

Let `S` be a unitary on a finite-dimensional complex inner product space and `Z` its principal
`R`-th root. Then `Z` is unitary, `Z ^ R = S`, `Z` commutes with every operator that commutes with
`S`, and `Z` acts on an eigenvector of `S` with eigenvalue `e^{iφ}`, `φ ∈ (-π, π]`, as
multiplication by `e^{iφ/R}`. For `s ≤ R`, the power `(Z†) ^ s` moves a sum of such eigenvectors
`ξ a` by at most `∑ a, |φ a| ‖ξ a‖`.

## Main results

* `CftAnyons.principalRoot_spec`: `module: principal-root.root`.
* `CftAnyons.principalRoot_apply_of_eigenvector`: `module: principal-root.eigen`.
* `CftAnyons.norm_star_principalRoot_pow_sub_le`: `module: principal-root.near`.
-/

@[expose] public section

open Complex

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private theorem isStarNormal_of_mem_unitary {S : H →L[ℂ] H} (hS : S ∈ unitary (H →L[ℂ] H)) :
    IsStarNormal S :=
  (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hS).1

/-- The root function at a point of the unit circle with phase in `(-π, π]`. -/
private theorem exp_arg_div (R : ℕ) {φ : ℝ} (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    exp (((exp (φ * I)).arg / R : ℝ) * I) = exp ((φ / R : ℝ) * I) := by
  rw [arg_exp_mul_I, (toIocMod_eq_self _).2 (by convert hφ using 2; ring)]

/-- The principal `R`-th root of a unitary `S` on a finite-dimensional space is unitary, its `R`-th
power is `S`, and it commutes with every operator that commutes with `S`.
`module: principal-root.root` -/
theorem principalRoot_spec (R : ℕ) (hR : 1 ≤ R) (S : H →L[ℂ] H) (hS : S ∈ unitary (H →L[ℂ] H)) :
    principalRoot R S ∈ unitary (H →L[ℂ] H) ∧ principalRoot R S ^ R = S ∧
      ∀ K : H →L[ℂ] H, Commute K S → Commute K (principalRoot R S) := by
  have := isStarNormal_of_mem_unitary hS
  have hc : ContinuousOn (fun z : ℂ ↦ exp ((z.arg / R : ℝ) * I)) (spectrum ℂ S) :=
    S.finite_spectrum.continuousOn _
  refine ⟨?_, ?_, fun K hK ↦ hK.cfc_of_finite_spectrum S.finite_spectrum _⟩
  · rw [principalRoot, cfc_unitary_iff _ S]
    intro z _
    rw [star_def, conj_mul', norm_exp_ofReal_mul_I]
    norm_num
  · rw [principalRoot, ← cfc_pow (fun z : ℂ ↦ exp ((z.arg / R : ℝ) * I)) R S]
    conv_rhs => rw [← cfc_id' ℂ S]
    refine cfc_congr fun z hz ↦ ?_
    have hz1 : ‖z‖ = 1 := by simpa using spectrum.subset_circle_of_unitary hS hz
    have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
    conv_rhs => rw [← norm_mul_exp_arg_mul_I z, hz1, ofReal_one, one_mul]
    rw [← exp_nat_mul]
    congr 1
    push_cast
    field_simp

/-- The principal `R`-th root acts on an eigenvector of `S` with eigenvalue `e^{iφ}`,
`φ ∈ (-π, π]`, as multiplication by `e^{iφ/R}`. At `R = 0` both sides use `φ / 0 = 0`.
`module: principal-root.eigen` -/
theorem principalRoot_apply_of_eigenvector (R : ℕ) (S : H →L[ℂ] H)
    (hS : S ∈ unitary (H →L[ℂ] H)) (φ : ℝ) (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) (ξ : H)
    (hξ : S ξ = exp (φ * I) • ξ) :
    principalRoot R S ξ = exp ((φ / R : ℝ) * I) • ξ := by
  have := isStarNormal_of_mem_unitary hS
  rw [principalRoot, ContinuousLinearMap.cfc_apply_of_apply_eq_smul _ S hξ, exp_arg_div R hφ]

/-- The bound `|e^{ix} - 1| ≤ |x|` at `x = -sφ/R` with `s ≤ R`. -/
private theorem norm_star_exp_pow_sub_one_le (R s : ℕ) (hs : s ≤ R) (φ : ℝ) :
    ‖star (exp ((φ / R : ℝ) * I)) ^ s - 1‖ ≤ |φ| := by
  have h : star (exp ((φ / R : ℝ) * I)) ^ s = exp (I * ((-(s * (φ / R)) : ℝ) : ℂ)) := by
    rw [star_def, ← exp_conj, ← exp_nat_mul]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I]
    push_cast
    ring
  refine h ▸ Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  calc (s : ℝ) * (|φ| / R) = (s / R) * |φ| := by ring
    _ ≤ 1 * |φ| := by
      gcongr
      exact div_le_one_of_le₀ (by exact_mod_cast hs) (by positivity)
    _ = |φ| := one_mul _

/-- For eigenvectors `ξ a` of a unitary `S` with eigenvalues `e^{iφ a}`, `φ a ∈ (-π, π]`, and
`s ≤ R`, the power `s` of the adjoint principal root moves `∑ a, ξ a` by at most
`∑ a, |φ a| ‖ξ a‖`. `module: principal-root.near` -/
theorem norm_star_principalRoot_pow_sub_le (R : ℕ) (S : H →L[ℂ] H)
    (hS : S ∈ unitary (H →L[ℂ] H)) {ι : Type*} [Fintype ι] (φ : ι → ℝ)
    (hφ : ∀ a, φ a ∈ Set.Ioc (-Real.pi) Real.pi) (ξ : ι → H)
    (hξ : ∀ a, S (ξ a) = exp (φ a * I) • ξ a) (s : ℕ) (hs : s ≤ R) :
    ‖(star (principalRoot R S) ^ s) (∑ a, ξ a) - ∑ a, ξ a‖ ≤ ∑ a, |φ a| * ‖ξ a‖ := by
  have := isStarNormal_of_mem_unitary hS
  have hc : ContinuousOn (fun z : ℂ ↦ exp ((z.arg / R : ℝ) * I)) (spectrum ℂ S) :=
    S.finite_spectrum.continuousOn _
  rw [principalRoot, ← cfc_star, ← cfc_pow .., map_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [ContinuousLinearMap.cfc_apply_of_apply_eq_smul _ S (hξ a), exp_arg_div R (hφ a),
    ← one_smul ℂ (ξ a), smul_smul, mul_one, ← sub_smul, norm_smul, one_smul]
  gcongr
  exact norm_star_exp_pow_sub_one_le R s hs (φ a)

end CftAnyons
