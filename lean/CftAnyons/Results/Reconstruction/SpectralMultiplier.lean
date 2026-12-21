/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SpectralMultiplier
public import CftAnyons.ForMathlib.FiniteOperatorAlgebra
public import CftAnyons.ForMathlib.OperatorTraceEigenbasis

/-!
# Finite spectral multiplier identities

Spectral multipliers act on matrix coefficients between energy levels. This gives
the multiplier calculus, the adjoint and commutation identities, and the homotopy identity
for the difference of left and right multiplication by the generators.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace ComplexConjugate
open ContinuousLinearMap Module

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H

section

variable {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K']

private noncomputable def levelProjection (D : K →L[ℂ] K) (a : ℝ) : K →L[ℂ] K :=
  cfc (fun x : ℝ ↦ if x = a then (1 : ℝ) else 0) D

private theorem levelProjection_eq_zero {D : K →L[ℂ] K} {a : ℝ} (ha : a ∉ spectrum ℝ D) :
    levelProjection D a = 0 := by
  unfold levelProjection
  rw [← cfc_zero ℝ D]
  apply cfc_congr
  intro x hx
  have hxa : x ≠ a := fun e ↦ ha (e ▸ hx)
  simp [hxa]

private theorem spectralMultiplier_eq_sum (D : K →L[ℂ] K) (D' : K' →L[ℂ] K')
    (φ : ℝ → ℂ) (X : K' →L[ℂ] K) :
    spectralMultiplier D D' φ X =
      ∑ a ∈ D.finite_real_spectrum.toFinset, ∑ b ∈ D'.finite_real_spectrum.toFinset,
        φ (a - b) • (levelProjection D a ∘L X ∘L levelProjection D' b) := by
  change (∑ᶠ (a : ℝ) (b : ℝ),
    φ (a - b) • (levelProjection D a ∘L X ∘L levelProjection D' b)) = _
  rw [finsum_eq_sum_of_support_subset _ (s := D.finite_real_spectrum.toFinset)]
  · apply Finset.sum_congr rfl
    intro a _
    apply finsum_eq_sum_of_support_subset
    intro b hb
    by_contra h
    exact hb (by simp [levelProjection_eq_zero (by simpa using h)])
  · intro a ha
    by_contra h
    exact ha (by simp [levelProjection_eq_zero (by simpa using h)])

private theorem spectralMultiplier_eq_zero_of_not_isSelfAdjoint_left {D : K →L[ℂ] K}
    (hD : ¬ IsSelfAdjoint D) (D' : K' →L[ℂ] K') (φ : ℝ → ℂ) (X : K' →L[ℂ] K) :
    spectralMultiplier D D' φ X = 0 := by
  simp [spectralMultiplier, cfc_apply_of_not_predicate D hD]

private theorem spectralMultiplier_eq_zero_of_not_isSelfAdjoint_right (D : K →L[ℂ] K)
    {D' : K' →L[ℂ] K'} (hD' : ¬ IsSelfAdjoint D') (φ : ℝ → ℂ) (X : K' →L[ℂ] K) :
    spectralMultiplier D D' φ X = 0 := by
  simp [spectralMultiplier, cfc_apply_of_not_predicate D' hD']

private theorem ext_of_eigenvector_pairings {D : K →L[ℂ] K} {D' : K' →L[ℂ] K'}
    (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D') {X Y : K' →L[ℂ] K}
    (h : ∀ (a b : ℝ) (x : K) (y : K'), D x = (a : ℂ) • x → D' y = (b : ℂ) • y →
      ⟪x, X y⟫_ℂ = ⟪x, Y y⟫_ℂ) : X = Y := by
  let u := hD.isSymmetric.eigenvectorBasis rfl
  let v := hD'.isSymmetric.eigenvectorBasis rfl
  apply ContinuousLinearMap.coe_injective
  apply v.toBasis.ext
  intro j
  apply InnerProductSpace.ext_inner_left_basis u.toBasis
  intro i
  exact h _ _ (u i) (v j) (hD.isSymmetric.apply_eigenvectorBasis rfl i)
    (hD'.isSymmetric.apply_eigenvectorBasis rfl j)

omit [FiniteDimensional ℂ K'] in
private theorem inner_comp_sub_apply_of_eigenvectors {D : K →L[ℂ] K} {D' : K' →L[ℂ] K'}
    (hD : IsSelfAdjoint D) (X : K' →L[ℂ] K) {a b : ℝ} {x : K} {y : K'}
    (hx : D x = (a : ℂ) • x) (hy : D' y = (b : ℂ) • y) :
    ⟪x, (D ∘L X - X ∘L D') y⟫_ℂ = ((a - b : ℝ) : ℂ) * ⟪x, X y⟫_ℂ := by
  simp only [sub_apply, comp_apply, inner_sub_right]
  have hsym : ⟪D x, X y⟫_ℂ = ⟪x, D (X y)⟫_ℂ := hD.isSymmetric x (X y)
  rw [← hsym, hx, hy]
  simp only [inner_smul_left, Complex.conj_ofReal, map_smul, inner_smul_right,
    Complex.ofReal_sub, sub_mul]

private theorem spectralMultiplier_comp_comp_of_commute_projections
    (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ : ℝ → ℂ) (P : K →L[ℂ] K) (P' : K' →L[ℂ] K')
    (hP : ∀ a, Commute P (levelProjection D a))
    (hP' : ∀ b, Commute P' (levelProjection D' b)) (X : K' →L[ℂ] K) :
    spectralMultiplier D D' φ (P ∘L X ∘L P') = P ∘L spectralMultiplier D D' φ X ∘L P' := by
  simp only [spectralMultiplier_eq_sum, comp_finsetSum, finsetSum_comp, comp_smul, smul_comp]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hleft (x : K) : levelProjection D a (P x) = P (levelProjection D a x) :=
    congr($((hP a).eq.symm) x)
  have hright (y : K') : P' (levelProjection D' b y) = levelProjection D' b (P' y) :=
    congr($((hP' b).eq) y)
  ext y
  simp only [comp_apply, smul_apply, hleft, hright]

end

/-- The multiplier scales the matrix coefficient between two eigenvectors.

`module: spectral-multiplier.eigenvector` -/
theorem inner_spectralMultiplier_apply {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ
    K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D') (φ : ℝ →
    ℂ) (X : K' →L[ℂ] K) (a b : ℝ) (ξ : K) (ξ' : K') (hξ : D ξ = (a : ℂ) • ξ) (hξ' : D' ξ' = (b : ℂ)
    • ξ') :
    ⟪ξ, spectralMultiplier D D' φ X ξ'⟫_ℂ = φ (a - b) * ⟪ξ, X ξ'⟫_ℂ := by
  classical
  rcases eq_or_ne ξ 0 with rfl | hξ₀
  · simp
  rcases eq_or_ne ξ' 0 with rfl | hξ'₀
  · simp
  have ha : a ∈ D.finite_real_spectrum.toFinset := by
    rw [Set.Finite.mem_toFinset, ← spectrum.preimage_algebraMap ℂ]
    exact mem_spectrum_of_apply_eq_smul hξ hξ₀
  have hb : b ∈ D'.finite_real_spectrum.toFinset := by
    rw [Set.Finite.mem_toFinset, ← spectrum.preimage_algebraMap ℂ]
    exact mem_spectrum_of_apply_eq_smul hξ' hξ'₀
  have hproj (u : ℝ) : (levelProjection D u)† = levelProjection D u :=
    IsSelfAdjoint.cfc
  have hterm (u v : ℝ) :
      ⟪ξ, (φ (u - v) • (levelProjection D u ∘L X ∘L levelProjection D' v)) ξ'⟫_ℂ =
        if a = u then if b = v then φ (u - v) * ⟪ξ, X ξ'⟫_ℂ else 0 else 0 := by
    rw [smul_apply, inner_smul_right, comp_apply, comp_apply, ← adjoint_inner_left, hproj]
    have hu := cfc_real_apply_of_apply_eq_smul
      (fun x : ℝ ↦ if x = u then (1 : ℝ) else 0) hD hξ
    have hv := cfc_real_apply_of_apply_eq_smul
      (fun x : ℝ ↦ if x = v then (1 : ℝ) else 0) hD' hξ'
    change levelProjection D u ξ = _ at hu
    change levelProjection D' v ξ' = _ at hv
    rw [hu, hv]
    by_cases h₁ : a = u <;> by_cases h₂ : b = v <;> simp [h₁, h₂]
  rw [spectralMultiplier_eq_sum]
  simp only [sum_apply, inner_sum, hterm]
  simp [ha, hb, Finset.sum_ite_eq]

/-- The multiplier is complex linear in the input operator.

`module: spectral-multiplier.linear` -/
theorem spectralMultiplier_smul_add {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ
    K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ : ℝ → ℂ) (c : ℂ) (X Y : K' →L[ℂ] K) :
    spectralMultiplier D D' φ (c • X + Y) = c • spectralMultiplier D D' φ X + spectralMultiplier D
      D' φ Y := by
  by_cases hD : IsSelfAdjoint D
  · by_cases hD' : IsSelfAdjoint D'
    · simp only [spectralMultiplier_eq_sum, comp_add, add_comp, comp_smul, smul_comp,
        smul_add, Finset.sum_add_distrib, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_comm (φ (a - b)) c]
    · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_right D hD']
  · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_left hD]

/-- The multiplier is complex linear in the function of the level difference.

`module: spectral-multiplier.linear_function` -/
theorem spectralMultiplier_fun_smul_add {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ
    K] [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ
    K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ ψ : ℝ → ℂ) (c : ℂ) (X : K' →L[ℂ] K) :
    spectralMultiplier D D' (fun w ↦ c * φ w + ψ w) X = c • spectralMultiplier D D' φ X +
      spectralMultiplier D D' ψ X := by
  by_cases hD : IsSelfAdjoint D
  · by_cases hD' : IsSelfAdjoint D'
    · simp only [spectralMultiplier_eq_sum, add_smul, mul_smul, Finset.sum_add_distrib,
        Finset.smul_sum]
    · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_right D hD']
  · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_left hD]

/-- The constant function one gives the identity on the space of input operators.

`module: spectral-multiplier.one` -/
theorem spectralMultiplier_one {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ
    K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D') (X : K'
    →L[ℂ] K) :
    spectralMultiplier D D' (fun _ ↦ 1) X = X := by
  apply ext_of_eigenvector_pairings hD hD'
  intro a b x y hx hy
  rw [inner_spectralMultiplier_apply D D' hD hD' _ X a b x y hx hy, one_mul]

/-- Composing spectral multipliers multiplies their coefficient functions.

`module: spectral-multiplier.product` -/
theorem spectralMultiplier_spectralMultiplier {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ ψ : ℝ → ℂ) (X : K' →L[ℂ] K) :
    spectralMultiplier D D' φ (spectralMultiplier D D' ψ X) = spectralMultiplier D D' (fun w ↦ φ w *
      ψ w) X := by
  by_cases hD : IsSelfAdjoint D
  · by_cases hD' : IsSelfAdjoint D'
    · apply ext_of_eigenvector_pairings hD hD'
      intro a b x y hx hy
      simp only [inner_spectralMultiplier_apply D D' hD hD' _ _ a b x y hx hy, mul_assoc]
    · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_right D hD']
  · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_left hD]

/-- Applying the difference of left and right generator multiplication multiplies the
coefficient function by the level difference.

`module: spectral-multiplier.commutator` -/
theorem comp_spectralMultiplier_sub {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ
    K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ : ℝ → ℂ) (X : K' →L[ℂ] K) :
    D ∘L spectralMultiplier D D' φ X - spectralMultiplier D D' φ X ∘L D' = spectralMultiplier D D'
      (fun w ↦ (w : ℂ) * φ w) X := by
  by_cases hD : IsSelfAdjoint D
  · by_cases hD' : IsSelfAdjoint D'
    · apply ext_of_eigenvector_pairings hD hD'
      intro a b x y hx hy
      rw [inner_comp_sub_apply_of_eigenvectors hD _ hx hy]
      simp only [inner_spectralMultiplier_apply D D' hD hD' _ _ a b x y hx hy, mul_assoc]
    · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_right D hD']
  · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_left hD]

/-- The multiplier of the generator difference has the coefficient function multiplied by the
level difference.

`module: spectral-multiplier.intertwiner` -/
theorem spectralMultiplier_comp_sub {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ
    K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ : ℝ → ℂ) (X : K' →L[ℂ] K) :
    spectralMultiplier D D' φ (D ∘L X - X ∘L D') = spectralMultiplier D D' (fun w ↦ (w : ℂ) * φ w) X
      := by
  by_cases hD : IsSelfAdjoint D
  · by_cases hD' : IsSelfAdjoint D'
    · apply ext_of_eigenvector_pairings hD hD'
      intro a b x y hx hy
      simp only [inner_spectralMultiplier_apply D D' hD hD' _ _ a b x y hx hy,
        inner_comp_sub_apply_of_eigenvectors hD _ hx hy]
      rw [← mul_assoc, mul_comm (φ (a - b)), mul_assoc]
    · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_right D hD']
  · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_left hD]

/-- Taking adjoints swaps the two operators and conjugates the coefficient at the opposite
level difference.

`module: spectral-multiplier.adjoint` -/
theorem adjoint_spectralMultiplier {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ
    K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ : ℝ → ℂ) (X : K' →L[ℂ] K) :
    (spectralMultiplier D D' φ X)† = spectralMultiplier D' D (fun w ↦ conj (φ (-w))) (X†) := by
  by_cases hD : IsSelfAdjoint D
  · by_cases hD' : IsSelfAdjoint D'
    · apply ext_of_eigenvector_pairings hD' hD
      intro a b x y hx hy
      have hadj (T : K' →L[ℂ] K) : ⟪x, (T†) y⟫_ℂ = conj (⟪y, T x⟫_ℂ) := by
        rw [adjoint_inner_right, inner_conj_symm]
      rw [hadj, inner_spectralMultiplier_apply D D' hD hD' φ X b a y x hy hx,
        inner_spectralMultiplier_apply D' D hD' hD _ (X†) a b x y hx hy, hadj,
        map_mul, neg_sub]
    · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_right D hD',
        spectralMultiplier_eq_zero_of_not_isSelfAdjoint_left hD']
  · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_left hD,
      spectralMultiplier_eq_zero_of_not_isSelfAdjoint_right D' hD]

/-- Left and right weights from the real functional calculus pass through the multiplier.

`module: spectral-multiplier.weights` -/
theorem spectralMultiplier_cfc_comp_comp_cfc {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ : ℝ → ℂ) (f f' : ℝ → ℝ) (X : K'
    →L[ℂ] K) :
    spectralMultiplier D D' φ (cfc f D ∘L X ∘L cfc f' D') = cfc f D ∘L spectralMultiplier D D' φ X
      ∘L cfc f' D' := by
  by_cases hD : IsSelfAdjoint D
  · by_cases hD' : IsSelfAdjoint D'
    · exact spectralMultiplier_comp_comp_of_commute_projections D D' φ _ _
        (fun a ↦ cfc_commute_cfc _ _ D) (fun b ↦ cfc_commute_cfc _ _ D') X
    · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_right D hD']
  · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_left hD]

/-- Left and right factors commuting with the respective generators pass through the
multiplier.

`module: spectral-multiplier.commuting` -/
theorem spectralMultiplier_comp_comp_of_commute {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [FiniteDimensional ℂ K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (φ : ℝ → ℂ) (P : K →L[ℂ] K) (P' : K'
    →L[ℂ] K') (hP : P ∘L D = D ∘L P) (hP' : P' ∘L D' = D' ∘L P') (X : K' →L[ℂ] K) :
    spectralMultiplier D D' φ (P ∘L X ∘L P') = P ∘L spectralMultiplier D D' φ X ∘L P' := by
  by_cases hD : IsSelfAdjoint D
  · by_cases hD' : IsSelfAdjoint D'
    · exact spectralMultiplier_comp_comp_of_commute_projections D D' φ P P'
        (fun a ↦ Commute.cfc_of_finite_spectrum D.finite_real_spectrum (show Commute P D from hP) _)
        (fun b ↦ Commute.cfc_of_finite_spectrum D'.finite_real_spectrum
          (show Commute P' D' from hP') _) X
    · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_right D hD']
  · simp [spectralMultiplier_eq_zero_of_not_isSelfAdjoint_left hD]

/-- The two compositions of the generator difference with the multiplier equal the identity
minus the remainder multiplier.

`module: spectral-multiplier.homotopy` -/
theorem spectralMultiplier_homotopy {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ
    K'] (D : K →L[ℂ] K) (D' : K' →L[ℂ] K') (hD : IsSelfAdjoint D) (hD' : IsSelfAdjoint D') (η g : ℝ
    → ℂ) (hg : ∀ w : ℝ, (w : ℂ) * g w = 1 - η w) (X : K' →L[ℂ] K) :
    D ∘L spectralMultiplier D D' g X - spectralMultiplier D D' g X ∘L D' = X - spectralMultiplier D
      D' η X ∧ spectralMultiplier D D' g (D ∘L X - X ∘L D') = X - spectralMultiplier D D' η X := by
  have hfun : (fun w : ℝ ↦ (w : ℂ) * g w) = fun w ↦ (-1 : ℂ) * η w + 1 := by
    funext w
    rw [hg w, neg_one_mul, sub_eq_add_neg, add_comm]
  rw [comp_spectralMultiplier_sub, spectralMultiplier_comp_sub, hfun,
    spectralMultiplier_fun_smul_add, spectralMultiplier_one D D' hD hD']
  simp [sub_eq_add_neg, add_comm]

end CftAnyons
