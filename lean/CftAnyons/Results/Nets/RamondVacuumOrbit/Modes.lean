/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# The modes of the periodic fermion

The modes with integer energies of a Fock representation along an orthonormal sequence `e`:
`ψ 0 = c(e 0) / √2`, and for `n ≥ 1` the annihilation operator `ψ n` and the creation operator
`ψ (-n)` at `e n`. They satisfy the canonical anticommutation relations
`ψ j ψ k + ψ k ψ j = δ_{j + k, 0}`. In particular `ψ 0 ^ 2 = 1 / 2`. The field at `i e 0` belongs to
no mode. It anticommutes with all of them, and on the vacuum it is a multiple of `ψ 0`. For the
periodic fermion `e n` is the unit vector `δₙ` of `ℓ²(ℕ)`. This is step 1 of
`module: ramond-vacuum-orbit.exists`.
-/

public section

namespace CftAnyons

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- The field at `f` anticommutes with the annihilation and the creation operator at an orthogonal
vector. -/
private theorem field_mul_of_inner_eq_zero (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1)
    {f g : h} (hfg : inner ℂ f g = 0) :
    c f * fieldAnnihilation c g + fieldAnnihilation c g * c f = 0 ∧
      c f * fieldCreation c g + fieldCreation c g * c f = 0 := by
  have h' : inner ℂ g f = 0 := inner_eq_zero_symm.mp hfg
  have h₁ := fieldAnnihilation_anticomm hsq f g
  have h₂ := fieldCreation_anticomm hsq f g
  have h₃ := fieldAnnihilation_mul_fieldCreation_add hsq f g
  have h₄ := fieldAnnihilation_mul_fieldCreation_add hsq g f
  rw [hfg, zero_smul] at h₃
  rw [h', zero_smul] at h₄
  rw [← fieldAnnihilation_add_fieldCreation c f]
  constructor
  · linear_combination (norm := noncomm_ring) h₁ + h₄
  · linear_combination (norm := noncomm_ring) h₂ + h₃

/-- An operator that anticommutes with the field anticommutes with its annihilation and creation
part. -/
private theorem mul_field_parts {T : F →L[ℂ] F} (hT : ∀ f, T * c f = -(c f * T)) (f : h) :
    T * fieldAnnihilation c f = -(fieldAnnihilation c f * T) ∧
      T * fieldCreation c f = -(fieldCreation c f * T) := by
  constructor
  · change T * ((2⁻¹ : ℂ) • (c _ + Complex.I • c _)) = -(((2⁻¹ : ℂ) • (c _ + Complex.I • c _)) * T)
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hT]
    module
  · change T * ((2⁻¹ : ℂ) • (c _ - Complex.I • c _)) = -(((2⁻¹ : ℂ) • (c _ - Complex.I • c _)) * T)
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hT]
    module

private theorem int_cases (k : ℤ) : k = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ (k = n ∨ k = -n) := by
  rcases lt_trichotomy k 0 with h | h | h
  · exact .inr ⟨k.natAbs, by omega, .inr (by omega)⟩
  · exact .inl h
  · exact .inr ⟨k.natAbs, by omega, .inl (by omega)⟩

/-- **The modes of the periodic fermion.** They satisfy the canonical anticommutation relations, the
adjoint of `ψ k` is `ψ (-k)`, the modes of positive index map the vacuum to zero, and
`√2 ψ 0 Ω = -i c(i e 0) Ω`. An operator that anticommutes with the field anticommutes with the modes,
and so does the field at `i e 0`. -/
theorem IsFockRep.exists_ramondModes [CompleteSpace F] (hc : IsFockRep c Ω) {e : ℕ → h}
    (he : Orthonormal ℂ e) :
    ∃ ψ : ℤ → (F →L[ℂ] F),
      ((√2 : ℂ) • ψ 0 = c (e 0) ∧ ∀ n : ℕ, 1 ≤ n →
        ψ n = fieldAnnihilation c (e n) ∧ ψ (-n) = fieldCreation c (e n)) ∧
      (∀ j k, ψ j * ψ k + ψ k * ψ j = if j + k = 0 then 1 else 0) ∧
      (∀ k x y, inner ℂ (ψ k x) y = inner ℂ x (ψ (-k) y)) ∧
      (∀ k, 1 ≤ k → ψ k Ω = 0) ∧
      (√2 : ℂ) • ψ 0 Ω = -(Complex.I • c (Complex.I • e 0) Ω) ∧
      (∀ T : F →L[ℂ] F, (∀ f, T * c f = -(c f * T)) → ∀ k, T * ψ k = -(ψ k * T)) ∧
      ∀ k, c (Complex.I • e 0) * ψ k = -(ψ k * c (Complex.I • e 0)) := by
  have hs : (√2 : ℂ) ≠ 0 := by norm_cast; positivity
  have hs' : (√2 : ℂ) * √2 = 2 := by norm_cast; simp
  let ψ : ℤ → (F →L[ℂ] F) := fun k ↦
    if k = 0 then (√2 : ℂ)⁻¹ • c (e 0)
    else if 0 < k then fieldAnnihilation c (e k.natAbs)
    else fieldCreation c (e k.natAbs)
  have h₀ : ψ 0 = (√2 : ℂ)⁻¹ • c (e 0) := ite_eq_left rfl
  have hp (n : ℕ) (hn : 1 ≤ n) : ψ n = fieldAnnihilation c (e n) := by
    simp only [ψ]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Int.natAbs_natCast]
  have hm (n : ℕ) (hn : 1 ≤ n) : ψ (-n) = fieldCreation c (e n) := by
    simp only [ψ]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Int.natAbs_neg, Int.natAbs_natCast]
  clear_value ψ
  have hin (m n : ℕ) : inner ℂ (e m) (e n) = if m = n then 1 else 0 :=
    orthonormal_iff_ite.mp he m n
  have hsq := hc.mul_self
  have hsa := hc.isSelfAdjoint
  -- The field at a multiple of `e 0` anticommutes with the modes of index not zero.
  have hz (z : ℂ) (n : ℕ) (hn : 1 ≤ n) :
      c (z • e 0) * ψ n + ψ n * c (z • e 0) = 0 ∧
        c (z • e 0) * ψ (-n) + ψ (-n) * c (z • e 0) = 0 := by
    rw [hp n hn, hm n hn]
    refine field_mul_of_inner_eq_zero hsq ?_
    rw [inner_smul_left, hin, ite_eq_right (by omega), mul_zero]
  have hz₁ (n : ℕ) (hn : 1 ≤ n) : ψ 0 * ψ n + ψ n * ψ 0 = 0 ∧ ψ 0 * ψ (-n) + ψ (-n) * ψ 0 = 0 := by
    have h := hz 1 n hn
    rw [one_smul] at h
    rw [h₀, smul_mul_assoc, mul_smul_comm, ← smul_add, h.1, smul_mul_assoc, mul_smul_comm,
      ← smul_add, h.2, smul_zero]
    exact ⟨rfl, rfl⟩
  refine ⟨ψ, ⟨?_, fun n hn ↦ ⟨hp n hn, hm n hn⟩⟩, fun j k ↦ ?_, fun k x y ↦ ?_, fun k hk ↦ ?_, ?_,
    fun T hT k ↦ ?_, fun k ↦ ?_⟩
  · rw [h₀, smul_inv_smul₀ hs]
  · rcases int_cases j with rfl | ⟨m, hm', rfl | rfl⟩ <;>
      rcases int_cases k with rfl | ⟨n, hn', rfl | rfl⟩
    · rw [h₀, smul_mul_smul_comm, hsq, he.1 0, smul_smul, ← add_smul,
        ite_eq_left (add_zero 0), ← mul_inv, hs']
      norm_num
    · rw [(hz₁ n hn').1, ite_eq_right (by omega)]
    · rw [(hz₁ n hn').2, ite_eq_right (by omega)]
    · rw [add_comm, (hz₁ m hm').1, ite_eq_right (by omega)]
    · rw [hp m hm', hp n hn', fieldAnnihilation_anticomm hsq, ite_eq_right (by omega)]
    · rw [hp m hm', hm n hn', fieldAnnihilation_mul_fieldCreation_add hsq, hin]
      by_cases h : m = n
      · rw [ite_eq_left h, ite_eq_left (by omega), one_smul]
      · rw [ite_eq_right h, ite_eq_right (by omega), zero_smul]
    · rw [add_comm, (hz₁ m hm').2, ite_eq_right (by omega)]
    · rw [hm m hm', hp n hn', add_comm, fieldAnnihilation_mul_fieldCreation_add hsq, hin]
      by_cases h : n = m
      · rw [ite_eq_left h, ite_eq_left (by omega), one_smul]
      · rw [ite_eq_right h, ite_eq_right (by omega), zero_smul]
    · rw [hm m hm', hm n hn', fieldCreation_anticomm hsq, ite_eq_right (by omega)]
  · rcases int_cases k with rfl | ⟨n, hn, rfl | rfl⟩
    · rw [neg_zero, h₀, smul_apply, smul_apply,
        inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
        ← ContinuousLinearMap.adjoint_inner_right, (hsa _).adjoint_eq]
    · rw [hm n hn, hp n hn, ← ContinuousLinearMap.adjoint_inner_right,
        adjoint_fieldAnnihilation hsa]
    · rw [neg_neg, hm n hn, hp n hn, ← ContinuousLinearMap.adjoint_inner_right,
        adjoint_fieldCreation hsa]
  · lift k to ℕ using by omega
    rw [hp k (by omega), hc.fieldAnnihilation_vacuum]
  · rw [h₀, smul_apply, smul_inv_smul₀ hs]
    exact eq_neg_of_add_eq_zero_left (hc.annihilate _)
  · rcases int_cases k with rfl | ⟨n, hn, rfl | rfl⟩
    · rw [h₀, mul_smul_comm, hT, smul_mul_assoc, smul_neg]
    · rw [hp n hn, (mul_field_parts hT _).1]
    · rw [hm n hn, (mul_field_parts hT _).2]
  · rcases int_cases k with rfl | ⟨n, hn, rfl | rfl⟩
    · have h : inner ℂ (Complex.I • e 0) (e 0) = -Complex.I := by
        rw [inner_smul_left, hin, ite_eq_left rfl, mul_one, Complex.conj_I]
      have h₁ := field_anticomm hsq (Complex.I • e 0) (e 0)
      rw [h, Complex.neg_re, Complex.I_re, neg_zero, mul_zero, Complex.ofReal_zero, zero_smul] at h₁
      rw [h₀, mul_smul_comm, eq_neg_of_add_eq_zero_left h₁, smul_mul_assoc, smul_neg]
    · exact eq_neg_of_add_eq_zero_left (hz _ n hn).1
    · exact eq_neg_of_add_eq_zero_left (hz _ n hn).2

end CftAnyons
