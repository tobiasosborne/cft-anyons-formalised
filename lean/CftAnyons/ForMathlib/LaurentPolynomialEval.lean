/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic

/-! # Evaluation and linear factors of Laurent polynomials -/

@[expose] public section

open scoped LaurentPolynomial Polynomial Topology
open Filter

namespace LaurentPolynomial

/-- A unit root of a Laurent polynomial gives a linear factor. -/
theorem T_sub_C_dvd_of_eval₂_eq_zero {R : Type*} [CommRing R] (P : R[T;T⁻¹]) (z : Rˣ)
    (hz : eval₂ (RingHom.id R) z P = 0) : T 1 - C (z : R) ∣ P := by
  obtain ⟨n, p, hp⟩ := P.exists_T_pow
  have he : p.IsRoot (z : R) := by
    rw [Polynomial.IsRoot, ← Polynomial.eval₂_id, ← eval₂_toLaurent, hp, map_mul, hz, zero_mul]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr he
  refine ⟨Polynomial.toLaurent q * T (-(n : ℤ)), ?_⟩
  have hc := congrArg (· * T (-(n : ℤ))) hp
  rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one] at hc
  rw [← hc, hq, map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, mul_assoc]

/-- Evaluation commutes with applying a ring homomorphism to the value. -/
theorem map_eval₂ {R S U : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring U]
    (f : R →+* S) (g : S →+* U) (z : Sˣ) (P : R[T;T⁻¹]) :
    g (eval₂ f z P) = eval₂ (g.comp f) (Units.map g.toMonoidHom z) P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, eval₂_C_mul_T, map_mul, RingHom.comp_apply, ← map_zpow]
    rfl

/-- Laurent evaluation at complex units preserves limits of their underlying complex values. -/
theorem tendsto_eval₂_of_coe {R α : Type*} [CommSemiring R] (f : R →+* ℂ)
    {l : Filter α} {z : α → ℂˣ} {z₀ : ℂˣ} (hz : Tendsto (fun a ↦ (z a : ℂ)) l (𝓝 (z₀ : ℂ)))
    (P : R[T;T⁻¹]) : Tendsto (fun a ↦ eval₂ f (z a) P) l (𝓝 (eval₂ f z₀ P)) := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | C_mul_T n a =>
    simp only [eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
    exact (hz.zpow₀ n (Or.inl z₀.ne_zero)).const_mul _

end LaurentPolynomial
