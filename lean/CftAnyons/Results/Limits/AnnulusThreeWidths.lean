/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The three-width criterion and the sewing defect -/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology
open Filter ContinuousLinearMap

namespace CftAnyons.Annulus

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The Gram operator of the one-step residual in terms of the first three widths.
`module: annulus-three-widths.residual_gram` -/
theorem adjoint_residual_mul_residual {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (Λ : K →L[ℂ] K) (hΛ : IsSelfAdjoint Λ) (X : K →L[ℂ] H) :
    let R := A ∘L X - X ∘L Λ
    let M : ℕ → (K →L[ℂ] K) := fun j ↦ X† ∘L (A ^ j) ∘L X
    R† ∘L R = M 2 - M 1 ∘L Λ - Λ ∘L M 1 + Λ ∘L M 0 ∘L Λ := by
  simp only [map_sub, adjoint_comp, hA.adjoint_eq, hΛ.adjoint_eq, sub_comp, comp_sub,
    ← mul_def, pow_zero, pow_one, pow_two]
  simp only [mul_def, comp_assoc, one_def, id_comp]
  abel

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]

private theorem width_adjoint (A : ∀ i, H i →L[ℂ] H i)
    (hA : ∀ i, IsSelfAdjoint (A i)) (X : ∀ i, K →L[ℂ] H i) (i : ι) (j : ℕ) :
    ((X i)† ∘L (A i ^ j) ∘L X i)† = (X i)† ∘L (A i ^ j) ∘L X i := by
  simp [adjoint_comp, comp_assoc, (hA i |>.pow j).adjoint_eq]

/-- The first two width limits force the limiting Gram operator to commute with the target.
`module: annulus-three-widths.commute` -/
theorem commute_of_tendsto
    (A : ∀ i, H i →L[ℂ] H i) (hA : ∀ i, IsSelfAdjoint (A i))
    (Λ : K →L[ℂ] K) (hΛ : IsSelfAdjoint Λ) (X : ∀ i, K →L[ℂ] H i) (G : K →L[ℂ] K) :
    let M : ι → ℕ → (K →L[ℂ] K) := fun i j ↦ (X i)† ∘L (A i ^ j) ∘L X i
    Tendsto (fun i ↦ M i 0) l (𝓝 G) → Tendsto (fun i ↦ M i 1) l (𝓝 (G * Λ)) →
      G * Λ = Λ * G := by
  intro M h₀ h₁
  have selfAdjointLimit (j : ℕ) (g : K →L[ℂ] K) (hg : Tendsto (fun i ↦ M i j) l (𝓝 g)) :
      g† = g := by
    have hc := (adjoint : (K →L[ℂ] K) ≃ₗᵢ⋆[ℂ] (K →L[ℂ] K)).continuous.continuousAt.tendsto.comp hg
    exact tendsto_nhds_unique (hc.congr fun i ↦ width_adjoint A hA X i j) hg
  have h := selfAdjointLimit 1 _ h₁
  rw [mul_def, adjoint_comp, hΛ.adjoint_eq, selfAdjointLimit 0 G h₀, ← mul_def] at h
  exact h.symm

/-- The three prescribed width limits are equivalent to Gram convergence and a vanishing residual.
`module: annulus-three-widths.equivalence` -/
theorem tendsto_widths_iff
    (A : ∀ i, H i →L[ℂ] H i) (hA : ∀ i, IsSelfAdjoint (A i))
    (Λ : K →L[ℂ] K) (hΛ : IsSelfAdjoint Λ) (X : ∀ i, K →L[ℂ] H i) (G : K →L[ℂ] K) :
    let R : (i : ι) → (K →L[ℂ] H i) := fun i ↦ A i ∘L X i - X i ∘L Λ
    let M : ι → ℕ → (K →L[ℂ] K) := fun i j ↦ (X i)† ∘L (A i ^ j) ∘L X i
    (Tendsto (fun i ↦ M i 0) l (𝓝 G) ∧ Tendsto (fun i ↦ M i 1) l (𝓝 (G * Λ)) ∧
      Tendsto (fun i ↦ M i 2) l (𝓝 (G * Λ ^ 2))) ↔
      (Tendsto (fun i ↦ M i 0) l (𝓝 G) ∧ Tendsto (fun i ↦ ‖R i‖) l (𝓝 0)) := by
  intro R M
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨h₀, ?_⟩
    have hg := ((h₂.sub (h₁.mul_const Λ)).sub (h₁.const_mul Λ)).add
      ((h₀.const_mul Λ).mul_const Λ)
    have hlim : G * Λ ^ 2 - G * Λ * Λ - Λ * (G * Λ) + Λ * G * Λ = 0 := by
      simp [pow_two, mul_assoc]
    rw [hlim] at hg
    have hGram : Tendsto (fun i ↦ (R i)† ∘L R i) l (𝓝 0) := by
      apply hg.congr
      intro i
      exact (adjoint_residual_mul_residual (A i) (hA i) Λ hΛ (X i)).symm
    simpa [Function.comp_def, norm_adjoint_comp_self, ← sq, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hGram.norm
  · rintro ⟨h₀, hR⟩
    let W (i : ι) := (X i)† ∘L R i
    have hXevent : ∀ᶠ i in l, ‖X i‖ ≤ ‖G‖ + 1 := by
      filter_upwards [h₀.norm.eventually_lt_const (lt_add_one ‖G‖)] with i hi
      have hGram : ‖M i 0‖ = ‖X i‖ * ‖X i‖ := by
        simpa [M, one_def, id_comp] using norm_adjoint_comp_self (X i)
      change ‖M i 0‖ < ‖G‖ + 1 at hi
      rw [hGram] at hi
      nlinarith [norm_nonneg (X i), norm_nonneg G]
    have hW : Tendsto W l (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g := fun i ↦ (‖G‖ + 1) * ‖R i‖)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [hXevent] with i hi
        exact (opNorm_comp_le _ _).trans (by rw [LinearIsometryEquiv.norm_map]; gcongr)
      · simpa using hR.const_mul (‖G‖ + 1)
    have h₁ : Tendsto (fun i ↦ M i 1) l (𝓝 (G * Λ)) := by
      have hh := (h₀.mul_const Λ).add hW
      rw [add_zero] at hh
      apply hh.congr
      intro i
      dsimp [W, R, M]
      simp [mul_def, comp_assoc, comp_sub, one_def, id_comp]
    have hcomm := commute_of_tendsto A hA Λ hΛ X G h₀ h₁
    have hWt : Tendsto (fun i ↦ (W i)†) l (𝓝 0) := by
      simpa [Function.comp_def] using adjoint.continuous.continuousAt.tendsto.comp hW
    have hGram : Tendsto (fun i ↦ (R i)† ∘L R i) l (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa [norm_adjoint_comp_self] using hR.mul hR
    have h₂ := (((h₀.const_mul Λ).mul_const Λ).add (hW.const_mul Λ)).add
      ((hWt.mul_const Λ).add hGram)
    rw [mul_zero, zero_mul, add_zero, add_zero, add_zero, ← hcomm, mul_assoc, ← pow_two] at h₂
    refine ⟨h₀, h₁, h₂.congr fun i ↦ ?_⟩
    have hAX : A i ∘L X i = X i ∘L Λ + R i := by dsimp [R]; abel
    have hM : M i 2 = (A i ∘L X i)† ∘L (A i ∘L X i) := by
      simp [M, pow_two, mul_def, adjoint_comp, comp_assoc, (hA i).adjoint_eq]
    rw [hM, hAX]
    simp only [M, W, pow_zero, one_def, id_comp, mul_def, map_add, adjoint_comp, hΛ.adjoint_eq,
      adjoint_adjoint, add_comp, comp_add, comp_assoc]
    abel

end Limits

/-- The sewing projection and the positive Gram representation of the sewing defect.
`module: annulus-three-widths.sewing` -/
theorem sewing_defect {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (Λ : K →L[ℂ] K) (_hΛ : IsSelfAdjoint Λ) (X : K →L[ℂ] H) :
    let M : ℕ → (K →L[ℂ] K) := fun j ↦ X† ∘L (A ^ j) ∘L X
    let R := A ∘L X - X ∘L Λ
    let Q := X ∘L Ring.inverse (M 0) ∘L X†
    let S := M 2 - M 1 ∘L Ring.inverse (M 0) ∘L M 1
    IsUnit (M 0) →
      IsStarProjection Q ∧ LinearMap.range Q.toLinearMap = LinearMap.range X.toLinearMap ∧
      Q ∘L X = X ∧ (1 - Q) ∘L A ∘L X = (1 - Q) ∘L R ∧
      S = ((1 - Q) ∘L A ∘L X)† ∘L ((1 - Q) ∘L A ∘L X) ∧ 0 ≤ S ∧ ‖S‖ ≤ ‖R‖ ^ 2 := by
  intro M R Q S hunit
  let V := Ring.inverse (M 0)
  have hM : M 0 = X† ∘L X := by simp [M, one_def, id_comp]
  have hMsa : IsSelfAdjoint (M 0) := by
    simp [hM, isSelfAdjoint_iff', adjoint_comp]
  have hVM : V * M 0 = 1 := Ring.inverse_mul_cancel _ hunit
  have hV : V† = V := by
    symm
    rw [← mul_one V]
    apply (Ring.inverse_mul_eq_iff_eq_mul (M 0) 1 (V†) hunit).2
    symm
    simpa [star_mul, star_eq_adjoint, hMsa.adjoint_eq, V] using congrArg star hVM
  have hQX : Q ∘L X = X := by
    change (X ∘L V ∘L X†) ∘L X = X
    rw [comp_assoc, comp_assoc, ← hM, ← mul_def, hVM, one_def, comp_id]
  have hQ : IsStarProjection Q := by
    refine ⟨?_, ?_⟩
    · change Q ∘L Q = Q
      change Q ∘L (X ∘L V ∘L X†) = Q
      rw [← comp_assoc, hQX]
    · change (X ∘L V ∘L X†)† = X ∘L V ∘L X†
      simp [adjoint_comp, comp_assoc, hV]
  have hRange : LinearMap.range Q.toLinearMap = LinearMap.range X.toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨V ((X†) y), rfl⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨X y, DFunLike.congr_fun hQX y⟩
  let L := (1 - Q) ∘L A ∘L X
  have hL : L = (1 - Q) ∘L R := by
    have hx : (1 - Q) ∘L X = 0 := by simp [sub_comp, hQX, one_def, id_comp]
    simp [L, R, comp_sub, ← comp_assoc (1 - Q) X Λ, hx]
  have hS : S = L† ∘L L := by
    have hi : (1 - Q) ∘L (1 - Q) = 1 - Q := hQ.one_sub.isIdempotentElem.eq
    dsimp only [L, S, M]
    simp only [adjoint_comp, hQ.one_sub.isSelfAdjoint.adjoint_eq, hA.adjoint_eq, comp_assoc,
      pow_two, pow_one, mul_def]
    rw [← comp_assoc (1 - Q) (1 - Q), hi, sub_comp, one_def, id_comp, comp_sub, comp_sub]
    congr 1
  refine ⟨hQ, hRange, hQX, hL, hS, ?_, ?_⟩
  · rw [hS]
    exact nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self L)
  · rw [hS, norm_adjoint_comp_self, hL, ← sq]
    have hnorm := (opNorm_comp_le (1 - Q) R).trans
      (mul_le_of_le_one_left (norm_nonneg R) hQ.one_sub.norm_le)
    gcongr

end CftAnyons.Annulus
