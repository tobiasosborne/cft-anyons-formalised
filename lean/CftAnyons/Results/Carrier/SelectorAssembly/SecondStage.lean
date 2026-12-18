/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.InnerMapIsometry
public import CftAnyons.ForMathlib.LoewnerForm
public import CftAnyons.ForMathlib.PiLpBlocks
public import CftAnyons.ForMathlib.PiLpMatrixTensor
public import CftAnyons.ForMathlib.RpowNegHalf
public import CftAnyons.Results.Carrier.CoherentMarkGap

/-!
# The second stage of the selector assembly

On `ℂⁿ ⊗ X = ⨁_{j < n} X` let `M` act as `A₂ ((2 - b) - Z⁻¹ (W + W†)) ⊗ 1` with `W = p T_θ`,
`p^n θ = 1`, `|p| = 1` and `b = 2 (1 - Z⁻¹)`. The isometry `U₂ v = a ⊗ v`, with the coherent
vector `a = n^{-1/2} ∑_j p^j e_j`, maps onto the kernel of `M`, and `M ≥ γ (1 - U₂ U₂†)` with
`γ = 16 A₂ / (Z n²)`.

This is a part of `module: selector-assembly`, step ⟨1⟩7.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexOrder

namespace CftAnyons.Selector

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

private theorem coeff_conj_mul (n : ℕ) (p : ℂ) (j j' : ℕ) :
    ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ j') *
        starRingEnd ℂ ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ j) =
      (n : ℂ)⁻¹ * (p ^ j' * starRingEnd ℂ (p ^ j)) := by
  have hnn : (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (n : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, Real.rpow_neg_half_mul_self (Nat.cast_nonneg n)]
    push_cast
    rfl
  rw [map_mul, Complex.conj_ofReal]
  linear_combination (p ^ j' * starRingEnd ℂ (p ^ j)) * hnn

omit [FiniteDimensional ℂ X] in
/-- The coherent isometry `v ↦ a ⊗ v` with `a = n^{-1/2} ∑_j p^j e_j`. -/
theorem exists_coherentIsometry {n : ℕ} (hn : n ≠ 0) {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ U₂ : X →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n ↦ X), ∀ v, U₂ v =
      WithLp.toLp 2 fun j : Fin n ↦ ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ (j : ℕ)) • v := by
  refine ⟨LinearIsometry.ofInnerMap _ fun v v' ↦ ?_, fun _ ↦ rfl⟩
  have hpp (j : ℕ) : starRingEnd ℂ (p ^ j) * p ^ j = 1 := by
    rw [Complex.conj_mul', norm_pow, hp]
    simp
  rw [PiLp.inner_apply]
  simp only [inner_smul_left, inner_smul_right]
  calc _ = ∑ _j : Fin n, (n : ℂ)⁻¹ * ⟪v, v'⟫_ℂ := Finset.sum_congr rfl fun j _ ↦ by
          linear_combination ⟪v, v'⟫_ℂ * coeff_conj_mul n p j j + (n : ℂ)⁻¹ * ⟪v, v'⟫_ℂ * hpp j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

/-- The second stage: if `M` acts on `⨁_{j < n} X` as `A₂ ((2 - b) - Z⁻¹ (W + W†)) ⊗ 1` with
`W = p T_θ`, then `M` vanishes on the range of the coherent isometry `U₂` and is at least
`16 A₂ / (Z n²)` on its orthogonal complement. -/
theorem coherent_second_stage [CompleteSpace X] {n : ℕ} [NeZero n] {p θ : ℂ} (hp : ‖p‖ = 1)
    (hpθ : p ^ n * θ = 1) {Z : ℝ} (hZ : 1 ≤ Z) {A₂ : ℝ} (hA₂ : 0 ≤ A₂)
    (U₂ : X →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n ↦ X))
    (hU₂ : ∀ v, U₂ v =
      WithLp.toLp 2 fun j : Fin n ↦ ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ (j : ℕ)) • v)
    (M : PiLp 2 (fun _ : Fin n ↦ X) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ X))
    (hM : ∀ (j j' : Fin n) (v v' : X), ⟪PiLp.single 2 j' v', M (PiLp.single 2 j v)⟫_ℂ =
      (A₂ : ℂ) * ((if j = j' then 2 else 0 : ℂ) - ((Z⁻¹ : ℝ) : ℂ) *
        (p * twistedShift n θ j' j + star (p * twistedShift n θ j j')) -
        ((2 * (1 - Z⁻¹) : ℝ) : ℂ) * (if j = j' then 1 else 0)) * ⟪v', v⟫_ℂ) :
    M ∘L (U₂.toContinuousLinearMap ∘L U₂.toContinuousLinearMap†) = 0 ∧
      (16 * A₂ / (Z * n ^ 2)) • (1 - U₂.toContinuousLinearMap ∘L U₂.toContinuousLinearMap†) ≤
        M := by
  set U := U₂.toContinuousLinearMap
  let e (j : Fin n) : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j 1
  let c (j : Fin n) : ℂ := (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ (j : ℕ)
  let W := p • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (twistedShift n θ)
  let a : EuclideanSpace ℂ (Fin n) := ∑ j : Fin n, p ^ (j : ℕ) • EuclideanSpace.basisFun (Fin n) ℂ j
  obtain ⟨hWu, hWn, hker, hnorm⟩ := CoherentMark.twistedShift_coherent_ground n p θ hp hpθ
  have hgap := CoherentMark.finite_order_unitary_gap n
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) W hWu hWn Z hZ
  set R : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (2 : ℝ) • 1 - Z⁻¹ • (W + star W)
  set b : ℝ := 2 * (1 - Z⁻¹)
  set P := (W - 1).ker.starProjection
  let A' : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := (A₂ : ℂ) • (R - b • 1)
  have hWe (j j' : Fin n) : ⟪e j', W (e j)⟫_ℂ = p * twistedShift n θ j' j := by
    simp [e, W, EuclideanSpace.inner_single_left]
  have hWse (j j' : Fin n) : ⟪e j', star W (e j)⟫_ℂ = star (p * twistedShift n θ j j') := by
    rw [star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm, hWe]
    rfl
  have hIe (j j' : Fin n) : ⟪e j', e j⟫_ℂ = if j = j' then 1 else 0 := by
    by_cases h : j = j'
    · subst h
      simp [e]
    · simp [e, EuclideanSpace.inner_single_left, h]
  have hA'e (j j' : Fin n) : ⟪e j', A' (e j)⟫_ℂ =
      (A₂ : ℂ) * ((if j = j' then 2 else 0 : ℂ) - ((Z⁻¹ : ℝ) : ℂ) *
        (p * twistedShift n θ j' j + star (p * twistedShift n θ j j')) -
        ((2 * (1 - Z⁻¹) : ℝ) : ℂ) * (if j = j' then 1 else 0)) := by
    simp only [A', R, smul_apply, sub_apply, add_apply, inner_smul_right,
      inner_sub_right, inner_add_right, RCLike.real_smul_eq_coe_smul (K := ℂ), hWe, hWse]
    erw [hIe]
    split_ifs <;> simp only [b, Complex.star_def, RCLike.ofReal_eq_complex_ofReal, map_mul] <;>
      push_cast <;> ring
  have ha (j : Fin n) : a j = p ^ (j : ℕ) := by
    simp [a]
  have hPe (j j' : Fin n) :
      ⟪e j', P (e j)⟫_ℂ = (n : ℂ)⁻¹ * (p ^ (j' : ℕ) * starRingEnd ℂ (p ^ (j : ℕ))) := by
    have hP : P (e j) = (⟪a, e j⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a := by
      have key : ∀ (K : Submodule ℂ (EuclideanSpace ℂ (Fin n))) [K.HasOrthogonalProjection],
          K = ℂ ∙ a → K.starProjection (e j) = (⟪a, e j⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a := by
        intro K _ hK
        subst hK
        exact Submodule.starProjection_singleton ℂ (e j)
      exact key _ hker
    rw [hP, inner_smul_right, hnorm, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp only [e, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, ha, map_one]
    push_cast
    ring
  have hUadj (j : Fin n) (v : X) : (U†) (PiLp.single 2 j v) = starRingEnd ℂ (c j) • v := by
    apply ext_inner_left ℂ
    intro w
    rw [adjoint_inner_right, PiLp.inner_single_right, inner_smul_right]
    simp only [U, LinearIsometry.coe_toContinuousLinearMap, hU₂, inner_smul_left]
    rfl
  have hUUe (j j' : Fin n) (v v' : X) : ⟪PiLp.single 2 j' v', (U ∘L U†) (PiLp.single 2 j v)⟫_ℂ =
      (n : ℂ)⁻¹ * (p ^ (j' : ℕ) * starRingEnd ℂ (p ^ (j : ℕ))) * ⟪v', v⟫_ℂ := by
    rw [comp_apply, ← adjoint_inner_left, hUadj, hUadj, inner_smul_left, inner_smul_right,
      Complex.conj_conj, ← mul_assoc, ← coeff_conj_mul]
  have hIs (j j' : Fin n) (v v' : X) :
      ⟪PiLp.single 2 j' v', (PiLp.single 2 j v : PiLp 2 (fun _ : Fin n ↦ X))⟫_ℂ =
      (if j = j' then 1 else 0) * ⟪v', v⟫_ℂ := by
    rw [PiLp.inner_single_left]
    by_cases h : j = j'
    · subst h
      simp
    · simp [h]
  have hM' (j j' : Fin n) (v v' : X) :
      ⟪PiLp.single 2 j' v', M (PiLp.single 2 j v)⟫_ℂ = ⟪e j', A' (e j)⟫_ℂ * ⟪v', v⟫_ℂ := by
    rw [hM, hA'e]
  have hAa : A' a = 0 := by
    have hWa : W a = a := by
      have ha : a ∈ (W - 1).ker := by
        erw [hker]
        exact Submodule.mem_span_singleton_self a
      simpa [sub_eq_zero] using LinearMap.mem_ker.mp ha
    have hRa := (hgap.2 a).mpr hWa
    simp only [A', smul_apply, sub_apply, one_apply_eq_self, hRa, sub_self, smul_zero]
  have hMU (v : X) : M (U v) = 0 := by
    have hUv : U v = ∑ j, PiLp.single 2 j (c j • v) := by
      rw [← PiLp.sum_single_apply_self (U v)]
      simp [U, hU₂, c]
    have hsum : ∑ j, c j • e j = ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) • a := by
      simp only [a, Finset.smul_sum, smul_smul, c, e, EuclideanSpace.basisFun_apply]
    have key (j' : Fin n) (v' : X) : ⟪PiLp.single 2 j' v', M (U v)⟫_ℂ = 0 := by
      calc ⟪PiLp.single 2 j' v', M (U v)⟫_ℂ = ⟪e j', A' (∑ j, c j • e j)⟫_ℂ * ⟪v', v⟫_ℂ := by
            rw [hUv, map_sum, inner_sum, map_sum, inner_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hM', map_smul, inner_smul_right, inner_smul_right]
            ring
        _ = 0 := by simp [hsum, hAa]
    apply ext_inner_left ℂ
    intro y
    rw [inner_zero_right, ← PiLp.sum_single_apply_self y, sum_inner]
    exact Finset.sum_eq_zero fun j' _ ↦ key j' (y j')
  have hpos : (M - (16 * A₂ / (Z * n ^ 2)) • (1 - U ∘L U†)).IsPositive := by
    refine PiLp.isPositive_of_inner_single _
      ((A₂ : ℂ) • (R - (b • 1 + (16 / (Z * n ^ 2)) • (1 - P))))
      ((le_def.mp hgap.1).smul_of_nonneg (Complex.zero_le_real.mpr hA₂)) ?_
    intro j j' v v'
    simp only [e] at hWe hWse hPe hIe
    rw [sub_apply, inner_sub_right, inner_real_smul_apply, sub_apply, one_apply_eq_self,
      inner_sub_right, hM, hIs, hUUe]
    simp only [R, smul_apply, sub_apply, add_apply, one_apply_eq_self, inner_smul_right,
      inner_sub_right,
      inner_add_right, RCLike.real_smul_eq_coe_smul (K := ℂ), hWe, hWse, hPe, hIe]
    split_ifs <;> simp only [b, Complex.star_def, RCLike.ofReal_eq_complex_ofReal, map_mul] <;>
      push_cast <;> ring
  refine ⟨?_, le_def.mpr hpos⟩
  ext x : 1
  rw [comp_apply, comp_apply, hMU, zero_apply]
end CftAnyons.Selector
