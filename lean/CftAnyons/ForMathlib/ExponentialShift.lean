/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CfcIntertwining
public import CftAnyons.ForMathlib.OperatorExponential
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Exponentials of shifted operators and transport by isometries

A sequence of elements of C⋆-algebras whose heats are almost contractive becomes contractive after
energy shifts that tend to zero. The remaining lemmas compute the exponential of a shifted operator,
carry it through a representation, and move an evolution estimate along an isometry.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Set Topology
open scoped ComplexOrder InnerProductSpace

namespace CftAnyons

/-- The norm of an exponential is at most the exponential of the norm. -/
theorem norm_exp_le_exp_norm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    [NormOneClass 𝔸] (x : 𝔸) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖x‖
  refine tsum_of_norm_bounded hs.hasSum fun n ↦ ?_
  rw [norm_smul, norm_inv, RCLike.norm_natCast, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

/-- An energy shift of an element of a C⋆-algebra after which its heat is contractive tends to
zero along a sequence whose heats are bounded by `exp (t ε)` eventually for every `ε`. -/
theorem exists_shift {𝔄 : ℕ → Type*} [∀ k, CStarAlgebra (𝔄 k)] (a : ∀ k, 𝔄 k)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((-t : ℂ) • a k)‖ ≤ Real.exp (t * ε)) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ k (t : ℝ), 0 ≤ t → ‖NormedSpace.exp ((-t : ℂ) • (a k + (δ k : ℂ) • (1 : 𝔄 k)))‖ ≤ 1 := by
  let D (k : ℕ) : Set ℝ := {δ | 0 ≤ δ ∧ ∀ t : ℝ, 0 ≤ t →
    ‖NormedSpace.exp ((-t : ℂ) • a k)‖ ≤ Real.exp (t * δ)}
  have hcl (k) : IsClosed (D k) := by
    have : D k = Ici 0 ∩ ⋂ t : ℝ, ⋂ _ : 0 ≤ t,
        {δ | ‖NormedSpace.exp ((-t : ℂ) • a k)‖ ≤ Real.exp (t * δ)} := by
      ext δ; simp [D]
    rw [this]
    exact isClosed_Ici.inter (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (by fun_prop))
  have hne (k) : (D k).Nonempty := by
    refine ⟨‖a k‖, norm_nonneg _, fun t ht ↦ ?_⟩
    cases subsingleton_or_nontrivial (𝔄 k)
    · rw [Subsingleton.elim (NormedSpace.exp _) (0 : 𝔄 k), norm_zero]; positivity
    · have h1 := norm_exp_le_exp_norm ((-t : ℂ) • a k)
      rwa [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht] at h1
  have hbd (k) : BddBelow (D k) := ⟨0, fun _ h ↦ h.1⟩
  have hmem (k) : sInf (D k) ∈ D k := (hcl k).csInf_mem (hne k) (hbd k)
  refine ⟨fun k ↦ sInf (D k), fun k ↦ (hmem k).1, ?_, fun k t ht ↦ ?_⟩
  · refine tendsto_order.2 ⟨fun x hx ↦ .of_forall fun k ↦ hx.trans_le (hmem k).1, fun x hx ↦ ?_⟩
    filter_upwards [h (x / 2) (half_pos hx)] with k hk
    exact (csInf_le (hbd k) ⟨(half_pos hx).le, hk⟩).trans_lt (half_lt_self hx)
  · have h1 := (hmem k).2 t ht
    let _ : NormedAlgebra ℚ (𝔄 k) := .restrictScalars ℚ ℂ _
    have hc : Commute ((-t : ℂ) • a k) (((-t * sInf (D k) : ℝ) : ℂ) • (1 : 𝔄 k)) :=
      (Commute.one_right _).smul_right _
    have he : NormedSpace.exp ((-t : ℂ) • (a k + ((sInf (D k) : ℝ) : ℂ) • (1 : 𝔄 k))) =
        ((Real.exp (-t * sInf (D k)) : ℝ) : ℂ) • NormedSpace.exp ((-t : ℂ) • a k) := by
      have e1 : (-t : ℂ) • (a k + ((sInf (D k) : ℝ) : ℂ) • (1 : 𝔄 k)) =
          (-t : ℂ) • a k + ((-t * sInf (D k) : ℝ) : ℂ) • (1 : 𝔄 k) := by
        rw [smul_add, smul_smul]; push_cast; rfl
      have e2 : NormedSpace.exp (((-t * sInf (D k) : ℝ) : ℂ) • (1 : 𝔄 k)) =
          ((Real.exp (-t * sInf (D k)) : ℝ) : ℂ) • (1 : 𝔄 k) := by
        rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
          ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
      rw [e1, NormedSpace.exp_add_of_commute hc, e2, mul_smul_comm, mul_one]
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp (-t * sInf (D k)) * Real.exp (t * sInf (D k)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp

/-- A self-adjoint exponential of norm at most one is a positive injective contraction. -/
theorem exp_heat_facts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : E →L[ℂ] E} (hS : IsSelfAdjoint S) (h : ‖NormedSpace.exp S‖ ≤ 1) :
    0 ≤ NormedSpace.exp S ∧ NormedSpace.exp S ≤ 1 ∧ Function.Injective ⇑(NormedSpace.exp S) := by
  have h0 : 0 ≤ NormedSpace.exp S := hS.exp_nonneg
  refine ⟨h0, (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).1 h, ?_⟩
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  obtain ⟨u, hu⟩ := NormedSpace.isUnit_exp S
  let v : E →L[ℂ] E := (u⁻¹ : (E →L[ℂ] E)ˣ)
  have hv : v * NormedSpace.exp S = 1 := by rw [← hu]; exact u.inv_mul
  exact Function.LeftInverse.injective (g := v) fun x ↦ DFunLike.congr_fun hv x

/-- The real and the complex scalar multiple of an operator have the same exponential. -/
theorem exp_real_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : E →L[ℂ] E) (t : ℝ) : NormedSpace.exp (-t • K) = NormedSpace.exp (-(t : ℂ) • K) := by
  refine congrArg NormedSpace.exp ?_
  ext1 x
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (-t) (K x)).trans (by push_cast; rfl)

/-- The heat of a shifted operator is the heat of the operator times a number. -/
theorem exp_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : E →L[ℂ] E) (t δ : ℝ) : NormedSpace.exp ((-t : ℂ) • (S + (δ : ℂ) • (1 : E →L[ℂ] E))) =
      ((Real.exp (-t * δ) : ℝ) : ℂ) • NormedSpace.exp (-t • S) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hc : Commute ((-t : ℂ) • S) (((-t * δ : ℝ) : ℂ) • (1 : E →L[ℂ] E)) :=
    (Commute.one_right _).smul_right _
  have e1 : (-t : ℂ) • (S + (δ : ℂ) • (1 : E →L[ℂ] E)) =
      (-t : ℂ) • S + ((-t * δ : ℝ) : ℂ) • (1 : E →L[ℂ] E) := by
    rw [smul_add, smul_smul]; push_cast; rfl
  have e2 : NormedSpace.exp (((-t * δ : ℝ) : ℂ) • (1 : E →L[ℂ] E)) =
      ((Real.exp (-t * δ) : ℝ) : ℂ) • (1 : E →L[ℂ] E) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [e1, NormedSpace.exp_add_of_commute hc, e2, mul_smul_comm, mul_one, exp_real_smul]

/-- A representation of a C⋆-algebra carries exponentials to exponentials and does not increase
norms. -/
theorem map_exp_shift {𝔄 E : Type*} [CStarAlgebra 𝔄] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) (S : 𝔄) (δ t : ℝ) :
    ‖NormedSpace.exp ((-t : ℂ) • (φ S + (δ : ℂ) • (1 : E →L[ℂ] E)))‖ ≤
      ‖NormedSpace.exp ((-t : ℂ) • (S + (δ : ℂ) • (1 : 𝔄)))‖ := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hb (x : 𝔄) : ‖φ x‖ ≤ ‖x‖ := NonUnitalStarAlgHom.norm_apply_le φ x
  have hc : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun x ↦ (hb x).trans_eq (one_mul _).symm
  have h := NormedSpace.map_exp φ hc ((-t : ℂ) • (S + (δ : ℂ) • (1 : 𝔄)))
  rw [map_smul, map_add, map_smul, map_one] at h
  rw [← h]
  exact hb _

/-- A contractive heat of a shifted element bounds the heat of the element. -/
theorem norm_exp_le_of_shift {𝔄 : Type*} [CStarAlgebra 𝔄] (a : 𝔄) {δ t : ℝ}
    (h : ‖NormedSpace.exp ((-t : ℂ) • (a + (δ : ℂ) • (1 : 𝔄)))‖ ≤ 1) :
    ‖NormedSpace.exp ((-t : ℂ) • a)‖ ≤ Real.exp (t * δ) := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  have hc : Commute ((-t : ℂ) • (a + (δ : ℂ) • (1 : 𝔄))) (((t * δ : ℝ) : ℂ) • (1 : 𝔄)) :=
    (Commute.one_right _).smul_right _
  have e1 : (-t : ℂ) • a = (-t : ℂ) • (a + (δ : ℂ) • (1 : 𝔄)) + ((t * δ : ℝ) : ℂ) • (1 : 𝔄) := by
    rw [smul_add, smul_smul, add_assoc, ← add_smul]
    push_cast
    simp
  have e2 : NormedSpace.exp (((t * δ : ℝ) : ℂ) • (1 : 𝔄)) =
      ((Real.exp (t * δ) : ℝ) : ℂ) • (1 : 𝔄) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [e1, NormedSpace.exp_add_of_commute hc, e2, mul_smul_comm, mul_one, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h

/-- An operator that intertwines two operators intertwines their powers. -/
theorem pow_comp_of_comp_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {W : E →L[ℂ] F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : B ∘L W = W ∘L A) (n : ℕ) : (B ^ n) ∘L W = W ∘L (A ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc (B ^ (n + 1)) ∘L W = (B ^ n) ∘L (B ∘L W) := by rw [pow_succ]; rfl
      _ = ((B ^ n) ∘L W) ∘L A := by rw [h]; rfl
      _ = _ := by rw [ih, pow_succ]; rfl

/-- Transport of the real time estimate along an isometry and an encoding. -/
theorem norm_evolution_transport {E F K H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {W : E →L[ℂ] F}
    (h1 : adjoint W ∘L W = 1) {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : B ∘L W = W ∘L A) (D : K →L[ℂ] E) {Z : K →L[ℂ] K} {z : ℂ} {T : H →L[ℂ] K} (hT : ‖T‖ ≤ 1)
    {V : H →L[ℂ] H} (hV : NormedSpace.exp (z • Z) ∘L T = T ∘L V) :
    ‖NormedSpace.exp (z • B) ∘L ((W ∘L D) ∘L T) - ((W ∘L D) ∘L T) ∘L V‖ ≤
      ‖NormedSpace.exp (z • A) ∘L D - D ∘L NormedSpace.exp (z • Z)‖ := by
  have hWn : ‖W‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self W).2 h1 x, one_mul]
  have he : NormedSpace.exp (z • B) ∘L W = W ∘L NormedSpace.exp (z • A) := by
    apply exp_comp_eq_comp_exp
    rw [ContinuousLinearMap.smul_comp, h, ContinuousLinearMap.comp_smul]
  have hkey : NormedSpace.exp (z • B) ∘L ((W ∘L D) ∘L T) - ((W ∘L D) ∘L T) ∘L V =
      W ∘L (NormedSpace.exp (z • A) ∘L D - D ∘L NormedSpace.exp (z • Z)) ∘L T := by
    have h2 : ((W ∘L D) ∘L T) ∘L V = (W ∘L D) ∘L NormedSpace.exp (z • Z) ∘L T := by rw [hV]; rfl
    have h3 : NormedSpace.exp (z • B) ∘L ((W ∘L D) ∘L T) =
        (W ∘L NormedSpace.exp (z • A)) ∘L D ∘L T := by rw [← he]; rfl
    rw [h2, h3, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rfl
  rw [hkey]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hWn).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)

end CftAnyons
