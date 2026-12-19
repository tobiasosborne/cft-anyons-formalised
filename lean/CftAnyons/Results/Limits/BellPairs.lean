/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BellPairVector
public import CftAnyons.Defs.QubitPrefixMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Trace

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Bell-pair expectations on prefix observables -/

@[expose] public section

open scoped InnerProductSpace
open WithLp ContinuousLinearMap

namespace CftAnyons

private abbrev Bits (n : ℕ) := Fin n → Fin 2

private abbrev supported {n : ℕ} (x : Bits n) : Prop :=
  (∀ j, x j = x j.rev) ∧ (∀ j, j = j.rev → x j = 0)

private noncomputable def amplitude (n : ℕ) : ℂ :=
  (2 : ℂ) ^ (↑(-(↑(n / 2) : ℝ) / 2) : ℂ)

private theorem bellPairs_coordinate {n : ℕ} (x : Bits n) :
    bellPairs n x = if supported x then amplitude n else 0 := rfl

private theorem amplitude_sq (n : ℕ) :
    amplitude n * star (amplitude n) = (2 ^ (n / 2) : ℂ)⁻¹ := by
  let r : ℝ := -(↑(n / 2) : ℝ) / 2
  have ha : amplitude n = ↑((2 : ℝ) ^ r) := by
    simpa only [amplitude, r, Complex.ofReal_ofNat] using
      (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) r).symm
  rw [ha, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show r + r = -(↑(n / 2) : ℝ) by dsimp [r]; ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]

private theorem left_or_reverse_left {n : ℕ} (j : Fin n) (hj : j ≠ j.rev) :
    j.val < n / 2 ∨ j.rev.val < n / 2 := by
  have hh : j.val ≠ j.rev.val := fun h ↦ hj (Fin.ext h)
  simp only [Fin.val_rev] at hh ⊢
  omega

private theorem reverse_not_left {n : ℕ} (j : Fin n) (hj : j.val < n / 2) :
    ¬j.rev.val < n / 2 := by
  simp only [Fin.val_rev]
  omega

private def extendHalf {n : ℕ} (u : Bits (n / 2)) : Bits n :=
  fun j ↦ if h : j.val < n / 2 then u ⟨j.val, h⟩
    else if h : j.rev.val < n / 2 then u ⟨j.rev.val, h⟩
    else 0

private theorem supported_extendHalf {n : ℕ} (u : Bits (n / 2)) :
    supported (extendHalf u) := by
  constructor
  · intro j
    simp only [extendHalf, Fin.rev_rev]
    by_cases hj : j.val < n / 2
    · rw [dite_eq_left hj, dite_eq_right (reverse_not_left j hj), dite_eq_left hj]
    · by_cases hr : j.rev.val < n / 2
      · rw [dite_eq_right hj, dite_eq_left hr, dite_eq_left hr]
      · rw [dite_eq_right hj, dite_eq_right hr, dite_eq_right hr, dite_eq_right hj]
  · intro j hj
    have hh : ¬ j.val < n / 2 := by
      intro h
      exact reverse_not_left j h (by rwa [← hj])
    simp [extendHalf, hh, ← hj]

private def halfEquiv (n : ℕ) : {x : Bits n // supported x} ≃ Bits (n / 2) where
  toFun x := x.val ∘ Fin.castLE (by omega)
  invFun u := ⟨extendHalf u, supported_extendHalf u⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    change extendHalf (x.val ∘ Fin.castLE _) j = x.val j
    unfold extendHalf
    split_ifs with h h'
    · rfl
    · exact (x.prop.1 j).symm
    · have he : j = j.rev := by
        by_contra hn
        exact (left_or_reverse_left j hn).elim h h'
      exact (x.prop.2 j he).symm
  right_inv u := by
    funext j
    change extendHalf u (Fin.castLE _ j) = _
    simp [extendHalf, j.isLt]

private theorem tail_injective {n k : ℕ} (hk : 2 * k ≤ n) {x y : Bits n}
    (hx : supported x) (hy : supported y) (ht : ∀ j : Fin n, k ≤ j.val → x j = y j) :
    x = y := by
  funext j
  by_cases hj : k ≤ j.val
  · exact ht j hj
  · rw [hx.1 j, hy.1 j]
    apply ht
    simp only [Fin.val_rev]
    omega

private theorem sum_prefix {n k : ℕ} (hk : k ≤ n) (f : Bits k → ℂ) :
    ∑ x : Bits n, f (x ∘ Fin.castLE hk) = (2 ^ (n - k) : ℂ) * ∑ x : Bits k, f x := by
  let e : Bits k × Bits (n - k) ≃ Bits n :=
    (Fin.appendEquiv k (n - k)).trans
      ((finCongr (Nat.add_sub_of_le hk)).arrowCongr (Equiv.refl (Fin 2)))
  have he (uv : Bits k × Bits (n - k)) : (e uv) ∘ Fin.castLE hk = uv.1 := by
    funext j
    change Fin.append uv.1 uv.2 (Fin.cast (Nat.add_sub_of_le hk).symm (Fin.castLE hk j)) = _
    rw [show Fin.cast (Nat.add_sub_of_le hk).symm (Fin.castLE hk j) =
      Fin.castAdd (n - k) j from Fin.ext rfl, Fin.append_left]
  rw [← Fintype.sum_equiv e (fun uv ↦ f uv.1) _ (by intro uv; rw [he]),
    ← Finset.univ_product_univ, Finset.sum_product]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.mul_sum]

private theorem sum_bell_support {n k : ℕ} (hk : 2 * k ≤ n) (f : Bits k → ℂ) :
    ∑ x : Bits n, (if supported x then f (x ∘ Fin.castLE (by omega : k ≤ n)) else 0) =
      (2 ^ (n / 2 - k) : ℂ) * ∑ u : Bits k, f u := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have h : k ≤ n / 2 := by omega
  have he (x : {x : Bits n // supported x}) :
      (halfEquiv n x) ∘ Fin.castLE h = x.val ∘ Fin.castLE (by omega : k ≤ n) := rfl
  rw [Fintype.sum_equiv (halfEquiv n) _ (fun u ↦ f (u ∘ Fin.castLE h))
    (fun x ↦ congrArg f (he x).symm)]
  exact sum_prefix h f

/-- The expectation of a prefix observable in the Bell-pair state is its normalized trace
when the prefix is no longer than half the register. `module: bell-pairs.trace` -/
theorem inner_bellPairs_eq_trace (n k : ℕ) (hk : 2 * k ≤ n)
    (a : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) :
    ⟪bellPairs n, Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ)
      (qubitPrefixMatrix (by omega : k ≤ n) a) (bellPairs n)⟫_ℂ = (2 ^ k : ℂ)⁻¹ * a.trace := by
  classical
  let initial (x : Bits n) := x ∘ Fin.castLE (by omega : k ≤ n)
  let M : Matrix (Bits n) (Bits n) ℂ := qubitPrefixMatrix (by omega : k ≤ n) a
  have hM (x y : Bits n) : M x y =
      if ∀ j : Fin n, k ≤ j.val → x j = y j then a (initial x) (initial y) else 0 := rfl
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul]
  have hdiag (x : Bits n) :
      ∑ y : Bits n, M x y * bellPairs n y * star (bellPairs n x) =
        if supported x then (2 ^ (n / 2) : ℂ)⁻¹ * a (initial x) (initial x) else 0 := by
    by_cases hx : supported x
    · rw [ite_eq_left hx, Finset.sum_eq_single x]
      · rw [hM, ite_eq_left (fun _ _ ↦ rfl), bellPairs_coordinate, ite_eq_left hx,
          mul_assoc, amplitude_sq, mul_comm]
      · intro y _ hne
        by_cases hy : supported y
        · have ht : ¬∀ j : Fin n, k ≤ j.val → x j = y j :=
            fun h ↦ hne (tail_injective hk hx hy h).symm
          rw [hM, ite_eq_right ht, zero_mul, zero_mul]
        · rw [bellPairs_coordinate (n := n) y, ite_eq_right hy, mul_zero, zero_mul]
      · simp
    · rw [ite_eq_right hx, bellPairs_coordinate (n := n) x, ite_eq_right hx, star_zero]
      simp only [mul_zero, Finset.sum_const_zero]
  change (∑ x : Bits n, ∑ y : Bits n, M x y * bellPairs n y * star (bellPairs n x)) = _
  simp_rw [hdiag]
  rw [sum_bell_support hk (fun u ↦ (2 ^ (n / 2) : ℂ)⁻¹ * a u u), ← Finset.mul_sum]
  change (2 ^ (n / 2 - k) : ℂ) * ((2 ^ (n / 2) : ℂ)⁻¹ * a.trace) = _
  have hpow : (2 ^ (n / 2) : ℂ) = 2 ^ (n / 2 - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow, mul_inv_rev]
  field_simp

private theorem bellPairs_norm (n : ℕ) : ‖bellPairs n‖ = 1 := by
  classical
  have hM : qubitPrefixMatrix (Nat.zero_le n) (1 : Matrix (Bits 0) (Bits 0) ℂ) = 1 := by
    ext x y
    have he : (∀ j : Fin n, 0 ≤ j.val → x j = y j) ↔ x = y := by
      simp only [zero_le, true_implies]
      exact funext_iff.symm
    change (if ∀ j : Fin n, 0 ≤ j.val → x j = y j then
      (1 : Matrix (Bits 0) (Bits 0) ℂ) (x ∘ Fin.castLE _) (y ∘ Fin.castLE _) else 0) =
      (1 : Matrix (Bits n) (Bits n) ℂ) x y
    have hp : (x ∘ Fin.castLE (Nat.zero_le n)) = y ∘ Fin.castLE (Nat.zero_le n) :=
      Subsingleton.elim (α := Bits 0) _ _
    simp only [he, Matrix.one_apply, hp, ↓reduceIte]
  have hh := inner_bellPairs_eq_trace n 0 (by omega) (1 : Matrix (Bits 0) (Bits 0) ℂ)
  have hh' : ⟪bellPairs n, bellPairs n⟫_ℂ = 1 := by
    simpa [hM, Matrix.trace_one, Fintype.card_fun] using hh
  have hn := inner_self_eq_norm_sq (𝕜 := ℂ) (bellPairs n)
  change (⟪bellPairs n, bellPairs n⟫_ℂ).re = _ at hn
  rw [hh', Complex.one_re] at hn
  nlinarith [norm_nonneg (bellPairs n)]

private theorem trace_unit_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm (ℂ ∙ v).starProjection).trace = 1 := by
  have hP : (ℂ ∙ v).starProjection = InnerProductSpace.rankOne ℂ v v := by
    ext x
    rw [Submodule.starProjection_unit_singleton ℂ hv, InnerProductSpace.rankOne_apply]
  rw [hP]
  let B := (EuclideanSpace.basisFun ι ℂ).toBasis
  change (LinearMap.toMatrix B B (InnerProductSpace.rankOne ℂ v v).toLinearMap).trace = _
  rw [← LinearMap.trace_eq_matrix_trace, InnerProductSpace.trace_rankOne,
    inner_self_eq_norm_sq_to_K, hv]
  simp

/-- The full Bell-pair projection has unit weight. A rank-one projection on the first qubits
has the normalized trace weight when the prefix is no longer than half the register.
`module: bell-pairs.raw_weight` -/
theorem bellPairs_weight (n : ℕ) :
    ‖bellPairs n‖ = 1 ∧ ⟪bellPairs n, (ℂ ∙ bellPairs n).starProjection (bellPairs n)⟫_ℂ = 1 ∧
      ∀ (k : ℕ) (hk : 2 * k ≤ n) (v : EuclideanSpace ℂ (Fin k → Fin 2)), ‖v‖ = 1 →
        ⟪bellPairs n, Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ)
          (qubitPrefixMatrix (by omega : k ≤ n)
            ((Matrix.toEuclideanCLM (n := Fin k → Fin 2) (𝕜 := ℂ)).symm (ℂ ∙ v).starProjection))
          (bellPairs n)⟫_ℂ = (2 ^ k : ℂ)⁻¹ := by
  refine ⟨bellPairs_norm n, ?_, ?_⟩
  · rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self _),
      inner_self_eq_norm_sq_to_K, bellPairs_norm]
    simp
  · intro k hk v hv
    rw [inner_bellPairs_eq_trace n k hk, trace_unit_projection v hv, mul_one]

end CftAnyons
