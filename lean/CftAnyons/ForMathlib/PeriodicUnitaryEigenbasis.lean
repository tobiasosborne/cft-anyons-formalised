/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Eigenbasis of a periodic unitary group

A strongly continuous one-parameter group of unitaries with period one has a Hilbert basis of
common eigenvectors. The basis can be chosen to contain a given invariant unit vector.

## Main results

* `eq_zero_of_fourierCoeff_eq_zero`: a continuous function on the circle with vanishing Fourier
  coefficients is zero.
* `exists_hilbertBasis_of_periodic_unitary`: the basis of eigenvectors.
-/

@[expose] public section

open AddCircle Function MeasureTheory
open scoped InnerProductSpace

/-- A continuous function on the circle whose Fourier coefficients all vanish is zero. -/
theorem eq_zero_of_fourierCoeff_eq_zero {T : ℝ} [Fact (0 < T)] {f : C(AddCircle T, ℂ)}
    (h : ∀ n, fourierCoeff f n = 0) : f = 0 := by
  have h0 : fourierCoeff f = 0 := funext h
  have hs := hasSum_fourier_series_of_summable (f := f) (by rw [h0]; exact summable_zero)
  simp only [h, zero_smul] at hs
  exact hs.unique hasSum_zero

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vectors on which the unitaries `U x` act by the character `x ↦ exp (2πimx)`. -/
private noncomputable def characterSpace (U : ℝ → unitary (H →L[ℂ] H)) (m : ℤ) : Submodule ℂ H :=
  ⨅ x : ℝ, ((U x : H →L[ℂ] H) - fourier m (x : AddCircle (1 : ℝ)) • 1).ker

private theorem mem_characterSpace {U : ℝ → unitary (H →L[ℂ] H)} {m : ℤ} {ξ : H} :
    ξ ∈ characterSpace U m ↔
      ∀ x : ℝ, (U x : H →L[ℂ] H) ξ = fourier m (x : AddCircle (1 : ℝ)) • ξ := by
  simp [characterSpace, Submodule.mem_iInf, sub_eq_zero]

private theorem isClosed_characterSpace (U : ℝ → unitary (H →L[ℂ] H)) (m : ℤ) :
    IsClosed (characterSpace U m : Set H) := by
  rw [characterSpace, Submodule.coe_iInf]
  exact isClosed_iInter fun x ↦ ContinuousLinearMap.isClosed_ker _

/-- Different characters have orthogonal eigenspaces. -/
private theorem orthogonalFamily_characterSpace (U : ℝ → unitary (H →L[ℂ] H)) :
    OrthogonalFamily ℂ (fun m ↦ characterSpace U m) fun m ↦ (characterSpace U m).subtypeₗᵢ := by
  intro m n hmn ξ η
  have hU (x : ℝ) : ⟪(ξ : H), (η : H)⟫_ℂ =
      fourier (n - m) (x : AddCircle (1 : ℝ)) * ⟪(ξ : H), (η : H)⟫_ℂ := by
    have h := ContinuousLinearMap.inner_map_map_of_mem_unitary (U x).2 (ξ : H) (η : H)
    rw [mem_characterSpace.mp ξ.2, mem_characterSpace.mp η.2, inner_smul_left, inner_smul_right,
      ← fourier_neg, ← mul_assoc, ← fourier_add, neg_add_eq_sub] at h
    exact h.symm
  have h1 := hU (1 / 2 / ((n - m : ℤ) : ℝ))
  have h2 := fourier_add_half_inv_index (sub_ne_zero.mpr hmn.symm) one_pos (0 : AddCircle (1 : ℝ))
  rw [zero_add, fourier_eval_zero] at h2
  rw [h2] at h1
  simpa [self_eq_neg] using h1

/-- The eigenspaces of the characters are complete: a vector orthogonal to all of them is zero. -/
private theorem eq_zero_of_forall_characterSpace {U : ℝ → unitary (H →L[ℂ] H)}
    (hadd : ∀ x y, U (x + y) = U x * U y) (hzero : U 0 = 1) (hone : U 1 = 1)
    (hcont : ∀ ξ : H, Continuous fun x ↦ (U x : H →L[ℂ] H) ξ) {η : H}
    (hη : ∀ m, ∀ ξ ∈ characterSpace U m, ⟪η, ξ⟫_ℂ = 0) : η = 0 := by
  have hper : Periodic (fun x ↦ (U x : H →L[ℂ] H) η) 1 := fun x ↦ by simp [hadd, hone]
  let F : C(AddCircle (1 : ℝ), H) :=
    ⟨hper.lift, continuous_coinduced_dom.mpr (hcont η)⟩
  have hF (x : ℝ) : F (x : AddCircle (1 : ℝ)) = (U x : H →L[ℂ] H) η := rfl
  have hint (n : ℤ) : Integrable (fun t ↦ fourier (-n) t • F t) (haarAddCircle (T := 1)) :=
    (Continuous.smul (map_continuous _) (map_continuous F)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmem (n : ℤ) : fourierCoeff F n ∈ characterSpace U n := by
    refine mem_characterSpace.mpr fun y ↦ ?_
    have hshift (t : AddCircle (1 : ℝ)) : (U y : H →L[ℂ] H) (fourier (-n) t • F t) =
        fourier n (y : AddCircle (1 : ℝ)) •
          (fourier (-n) (t + (y : AddCircle (1 : ℝ))) • F (t + (y : AddCircle (1 : ℝ)))) := by
      induction t using QuotientAddGroup.induction_on with
      | H x =>
        have h1 : fourier n (y : AddCircle (1 : ℝ)) * fourier (-n) (y : AddCircle (1 : ℝ)) = 1 := by
          rw [← fourier_add, add_neg_cancel, fourier_zero]
        have h2 : fourier (-n) ((x : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ))) =
            fourier (-n) (x : AddCircle (1 : ℝ)) * fourier (-n) (y : AddCircle (1 : ℝ)) := by
          simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
        have h3 : F ((x : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ))) =
            (U y : H →L[ℂ] H) ((U x : H →L[ℂ] H) η) := by
          rw [← AddCircle.coe_add, hF, add_comm x y, hadd]
          rfl
        rw [h3, h2, smul_smul, mul_left_comm, h1, mul_one, map_smul]
        rfl
    rw [fourierCoeff, ← ContinuousLinearMap.integral_comp_comm _ (hint n)]
    simp_rw [hshift]
    rw [integral_smul, integral_add_right_eq_self fun t ↦ fourier (-n) t • F t]
  let f : C(AddCircle (1 : ℝ), ℂ) := ⟨fun t ↦ ⟪η, F t⟫_ℂ, by fun_prop⟩
  have hf : f = 0 := by
    refine eq_zero_of_fourierCoeff_eq_zero fun n ↦ ?_
    rw [← hη n _ (hmem n), fourierCoeff, fourierCoeff, ← integral_inner (hint n)]
    exact integral_congr_ae (.of_forall fun t ↦ (inner_smul_right _ _ _).symm)
  have h0 : f ((0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by rw [hf]; rfl
  change ⟪η, F ((0 : ℝ) : AddCircle (1 : ℝ))⟫_ℂ = 0 at h0
  rw [hF, hzero] at h0
  exact inner_self_eq_zero.mp h0

/-- A strongly continuous group of unitaries `U x`, `x ∈ ℝ`, with period one has a Hilbert basis of
common eigenvectors, on which `U x` acts by the characters `exp (2πimx)`, `m ∈ ℤ`. A given invariant
unit vector `Ω` can be taken as a member of the basis. -/
theorem exists_hilbertBasis_of_periodic_unitary {U : ℝ → unitary (H →L[ℂ] H)}
    (hadd : ∀ x y, U (x + y) = U x * U y) (hone : U 1 = 1)
    (hcont : ∀ ξ : H, Continuous fun x ↦ (U x : H →L[ℂ] H) ξ) {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hinv : ∀ x, (U x : H →L[ℂ] H) Ω = Ω) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (o : ι) (m : ι → ℤ), b o = Ω ∧
      ∀ i (x : ℝ), (U x : H →L[ℂ] H) (b i) =
        Complex.exp (2 * Real.pi * Complex.I * m i * x) • b i := by
  have hzero : U 0 = 1 := by simpa using hadd 0 0
  have hc (m : ℤ) : CompleteSpace (characterSpace U m) :=
    (isClosed_characterSpace U m).completeSpace_coe
  have hs (m : ℤ) : Orthonormal ℂ
      ((↑) : {ξ : characterSpace U m | (ξ : H) = Ω} → characterSpace U m) := by
    refine ⟨fun ξ ↦ ?_, fun ξ η h ↦ (h (Subtype.ext (Subtype.ext (ξ.2.trans η.2.symm)))).elim⟩
    exact (congrArg norm ξ.2).trans hΩ
  choose w c hw hcoe using fun m ↦ (hs m).exists_hilbertBasis_extension
  have hon := (orthogonalFamily_characterSpace U).orthonormal_sigma_orthonormal
    fun m ↦ (c m).orthonormal
  have hbot : (Submodule.span ℂ (Set.range fun a : Σ m, w m ↦
      (characterSpace U a.1).subtypeₗᵢ (c a.1 a.2)))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun η hη ↦ ?_
    refine eq_zero_of_forall_characterSpace hadd hzero hone hcont fun m ξ hξ ↦ ?_
    have hsum := ((c m).hasSum_repr ⟨ξ, hξ⟩).mapL
      (innerSL ℂ η ∘L (characterSpace U m).subtypeL)
    refine hsum.unique (hasSum_zero.congr_fun fun j ↦ ?_)
    have hj : ⟪η, (c m j : H)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ η).mp hη _ (Submodule.subset_span ⟨⟨m, j⟩, rfl⟩)
    simp [hj]
  have hΩ0 : Ω ∈ characterSpace U 0 := mem_characterSpace.mpr fun x ↦ by simp [hinv]
  refine ⟨Σ m, w m, HilbertBasis.mkOfOrthogonalEqBot hon hbot, ⟨0, ⟨Ω, hΩ0⟩, hw 0 rfl⟩,
    Sigma.fst, ?_, fun i x ↦ ?_⟩
  · simp [hcoe]
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    have h := mem_characterSpace.mp (c i.1 i.2).2 x
    rw [fourier_coe_apply, Complex.ofReal_one, div_one] at h
    exact h
