/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FusionRing
public import CftAnyons.ForMathlib.ConjugateEmbedding
public import CftAnyons.ForMathlib.NonnegMatrixEigenvalue
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Conjugates of the Frobenius–Perron dimension

Module `fpdim-conjugate`. Every complex character of a fusion ring is dominated by a
Frobenius–Perron dimension, strictly so on elements that contain the unit and a label where the two
differ.

## Main results

* `CftAnyons.FusionRing.IsFPDim.isIntegral`: the values are algebraic integers.
* `CftAnyons.FusionRing.IsFPDim.norm_le`, `CftAnyons.FusionRing.IsFPDim.norm_map_le`: complex
  characters are dominated on the basis and on nonnegative elements.
* `CftAnyons.FusionRing.IsFPDim.norm_lt`: the strict inequality.
* `CftAnyons.FusionRing.IsFPDim.exists_numberField`: the values lie in a number field.
* `CftAnyons.FusionRing.IsFPDim.exists_conj`: a dimension that is not integral has a conjugate
  different from it.
-/

public section

namespace CftAnyons.FusionRing.IsFPDim

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] {F : FusionRing ι R}
  {d : R →+* ℝ}

/-- The values of a Frobenius–Perron dimension are algebraic integers.
`module: fpdim-conjugate.alg_int` -/
theorem isIntegral (_ : F.IsFPDim d) (X : R) : IsIntegral ℤ (d X) :=
  have : Module.Finite ℤ R := .of_basis F.basis
  (IsIntegral.of_finite ℤ X).map d.toIntAlgHom

/-- A complex character is dominated on the basis by a Frobenius–Perron dimension.
`module: fpdim-conjugate.bound` -/
theorem norm_le (hd : F.IsFPDim d) (χ : R →+* ℂ) (x : ι) : ‖χ (F.basis x)‖ ≤ d (F.basis x) := by
  refine Matrix.norm_le_of_mulVec_eq_smul (A := .of fun z w ↦ (F.N x z w : ℝ))
    (u := fun w ↦ χ (F.basis w)) (fun _ _ ↦ Nat.cast_nonneg _) hd (funext fun z ↦ ?_)
    (fun h0 ↦ ?_) (funext fun z ↦ ?_)
  · change ∑ w, (F.N x z w : ℝ) * d (F.basis w) = d (F.basis x) * d (F.basis z)
    rw [← map_mul, basis_mul_basis, map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [map_nsmul, nsmul_eq_mul]
  · simpa using congrFun h0 F.unit
  · change ∑ w, ((F.N x z w : ℝ) : ℂ) * χ (F.basis w) = χ (F.basis x) * χ (F.basis z)
    rw [← map_mul, basis_mul_basis, map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [map_nsmul, nsmul_eq_mul, Complex.ofReal_natCast]

/-- A complex character is dominated on nonnegative elements by a Frobenius–Perron dimension.
`module: fpdim-conjugate.bound` -/
theorem norm_map_le (hd : F.IsFPDim d) (χ : R →+* ℂ) {X : R} (hX : F.IsNonneg X) :
    ‖χ X‖ ≤ d X := by
  rw [← F.basis.sum_repr X, map_sum, map_sum]
  refine norm_sum_le_of_le _ fun x _ ↦ ?_
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, norm_mul, Complex.norm_intCast,
    ← Int.cast_abs, abs_of_nonneg (hX x)]
  exact mul_le_mul_of_nonneg_left (hd.norm_le χ x) (Int.cast_nonneg (hX x))

/-- If a complex character differs from the Frobenius–Perron dimension at the label `y`, it is
strictly dominated on nonnegative elements that contain the unit and `y`.
`module: fpdim-conjugate.strict` -/
theorem norm_lt (hd : F.IsFPDim d) (χ : R →+* ℂ) (y : ι) (X : R)
    (hy : χ (F.basis y) ≠ d (F.basis y)) (hX : F.IsNonneg X) (hX_unit : 1 ≤ F.basis.repr X F.unit)
    (hX_y : 1 ≤ F.basis.repr X y) : ‖χ X‖ < d X := by
  have hy_unit : F.unit ≠ y := by
    rintro rfl
    simp at hy
  -- Split off the unit and `y`. The rest is still nonnegative.
  obtain ⟨Z, rfl⟩ : ∃ Z, X = 1 + F.basis y + Z := ⟨_, (add_sub_cancel _ X).symm⟩
  have hZ : F.IsNonneg Z := fun x ↦ by
    have hx := hX x
    simp only [← F.basis_unit, map_add, Finsupp.add_apply, F.basis.repr_self_apply] at *
    grind
  have hlt : ‖1 + χ (F.basis y)‖ < 1 + d (F.basis y) := by
    have hle := hd.norm_le χ y
    refine (norm_add_le _ _).trans (by simpa using hle) |>.lt_of_ne fun heq ↦ hy ?_
    have htri := norm_add_le 1 (χ (F.basis y))
    rw [norm_one] at htri
    have hnorm : ‖χ (F.basis y)‖ = d (F.basis y) := by linarith
    have hray : SameRay ℝ 1 (χ (F.basis y)) := sameRay_iff_norm_add.2 (by rw [heq, hnorm, norm_one])
    simpa [hnorm] using hray.norm_smul_eq
  simp only [map_add, map_one]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hlt (hd.norm_map_le χ hZ))

/-- The values of a Frobenius–Perron dimension lie in a number field.
`module: fpdim-conjugate.number_field` -/
theorem exists_numberField (hd : F.IsFPDim d) : ∃ (K : IntermediateField ℚ ℂ) (δ : R →+* K),
    FiniteDimensional ℚ K ∧ ∀ X, ((δ X : K) : ℂ) = (d X : ℂ) := by
  let S : Set ℂ := Set.range fun x ↦ (d (F.basis x) : ℂ)
  have hS (X : R) : (Complex.ofRealHom.comp d) X ∈ IntermediateField.adjoin ℚ S := by
    rw [← F.basis.sum_repr X, map_sum]
    refine sum_mem fun x _ ↦ ?_
    rw [map_zsmul]
    exact zsmul_mem (IntermediateField.subset_adjoin ℚ S ⟨x, rfl⟩) _
  refine ⟨_, (Complex.ofRealHom.comp d).codRestrict _ hS,
    IntermediateField.finiteDimensional_adjoin ?_, fun _ ↦ rfl⟩
  rintro _ ⟨x, rfl⟩
  exact ((hd.isIntegral _).map Complex.ofRealHom.toIntAlgHom).tower_top

/-- A Frobenius–Perron dimension with a value that is not an integer has a conjugate different from
it: an embedding `φ` of a number field that contains the values moves one of them.
`module: fpdim-conjugate.exists_conj` -/
theorem exists_conj (hd : F.IsFPDim d) (h : ∃ x, ∀ n : ℤ, d (F.basis x) ≠ n) :
    ∃ (K : IntermediateField ℚ ℂ) (δ : R →+* K) (φ : K →+* ℂ), FiniteDimensional ℚ K ∧
      (∀ X, ((δ X : K) : ℂ) = (d X : ℂ)) ∧ ∃ y, φ (δ (F.basis y)) ≠ d (F.basis y) := by
  obtain ⟨K, δ, hK, hδ⟩ := hd.exists_numberField
  obtain ⟨x, hx⟩ := h
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hK }
  have hmem : δ (F.basis x) ∉ (algebraMap ℚ K).range := by
    rintro ⟨q, hq⟩
    have hq' : (q : ℝ) = d (F.basis x) := by
      have : (q : ℂ) = d (F.basis x) := by
        rw [← hδ, ← hq]
        exact (eq_ratCast (algebraMap ℚ ℂ) q).symm
      exact_mod_cast this
    have hint : IsIntegral ℤ q :=
      (isIntegral_algHom_iff (Rat.castHom ℝ).toIntAlgHom Rat.cast_injective).1
        (by simpa [hq'] using hd.isIntegral (F.basis x))
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    exact hx n (by simpa using hq'.symm)
  obtain ⟨φ, hφ⟩ := NumberField.exists_ringHom_apply_ne ℂ hmem (K.val : K →+* ℂ)
  exact ⟨K, δ, φ, hK, hδ, x, by simpa [← hδ] using hφ⟩

end CftAnyons.FusionRing.IsFPDim
