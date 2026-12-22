/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.ForMathlib.AnticommutingKernels
import CftAnyons.ForMathlib.InvariantClosureProjection

/-!
# Shale–Stinespring: implementers of real orthogonal maps

Let `(c, Ω)` and `(c₂, Ω₂)` be Fock representations of `h` and `h₂`, and `R : h ≃ h₂` a real-linear
isometry. If the antilinear part of `R` is Hilbert–Schmidt, a unitary `U` with `U c(f) = c₂(R f) U`
exists. It is unique up to a phase, and `1 - |⟪Ω₂, U Ω⟫| ^ 2` is at most the square of the
Hilbert–Schmidt norm of the antilinear part.

The field `c₂ ∘ R` satisfies the relations of a field, so it only needs a vacuum: a unit vector that
its annihilation parts map to zero. The projection of `Ω₂` onto the common kernel of all but
finitely many of them is not zero, and the remaining ones are treated one after the other.
-/

@[expose] public section

open Complex ContinuousLinearMap
open scoped ENNReal

namespace CftAnyons.IsFockRep

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- Two unitaries that intertwine the field of a Fock representation with the same operators differ
by a phase. `module: shale-stinespring.unique` -/
theorem exists_eq_smul_of_implements (hc : IsFockRep c Ω) {h₂ F₂ : Type*}
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [NormedAddCommGroup F₂]
    [InnerProductSpace ℂ F₂] [CompleteSpace F₂] {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {R : h → h₂}
    {U V : F ≃ₗᵢ[ℂ] F₂}
    (hU : ∀ f x, U (c f x) = c₂ (R f) (U x)) (hV : ∀ f x, V (c f x) = c₂ (R f) (V x)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, V x = z • U x := by
  obtain ⟨z, hz⟩ := hc.eq_smul_one (T := (V.trans U.symm : F →L[ℂ] F)) fun f ↦
    ContinuousLinearMap.ext fun x ↦ U.injective (by simp [hU, hV])
  have hz' (x : F) : V x = z • U x := by
    simpa using congrArg U (DFunLike.congr_fun hz x)
  refine ⟨z, ?_, hz'⟩
  simpa [norm_smul, hc.norm_vacuum] using (congrArg norm (hz' Ω)).symm

variable {h₂ F₂ : Type*} [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
  [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
  {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂}

/-! ### The field `c₂ ∘ R` -/

section pullback

variable (hc₂ : IsFockRep c₂ Ω₂) (R : h ≃ₗᵢ[ℝ] h₂)

include hc₂

/-- The field `c₂ ∘ R` with a unit vector `x` that its annihilation parts map to zero is a Fock
representation. Cyclicity follows from the irreducibility of `c₂`. `db: fock-representation` -/
theorem comp_equiv {x : F₂} (hx : ‖x‖ = 1)
    (hb : ∀ f, fieldAnnihilation (c₂ ∘ₗ R.toLinearIsometry.toLinearMap) f x = 0) :
    IsFockRep (c₂ ∘ₗ R.toLinearIsometry.toLinearMap) x := by
  obtain ⟨hsa, hsq⟩ := field_comp_isometry hc₂.isSelfAdjoint hc₂.mul_self R.toLinearIsometry
  set C := c₂ ∘ₗ R.toLinearIsometry.toLinearMap
  refine ⟨hsa, hsq, fun f ↦ ?_, hx, ?_⟩
  · have h₁ := hb f
    rwa [fieldAnnihilation, smul_apply, smul_eq_zero_iff_right (by norm_num)] at h₁
  let A := Algebra.adjoin ℂ (Set.range C)
  let W : Submodule ℂ F₂ := A.toSubmodule.map (ContinuousLinearMap.apply ℂ F₂ x).toLinearMap
  have hW (f) : ∀ v ∈ W, C f v ∈ W := by
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨C f * T, A.mul_mem (Algebra.subset_adjoin ⟨f, rfl⟩) hT, rfl⟩
  have hxW : x ∈ W.topologicalClosure := W.le_topologicalClosure ⟨1, one_mem A, rfl⟩
  obtain ⟨z, hz⟩ := hc₂.eq_smul_one (T := W.topologicalClosure.starProjection) fun g ↦
    ContinuousLinearMap.ext fun v ↦ by
      have hg : c₂ g = C (R.symm g) := congrArg c₂ (R.apply_symm_apply g).symm
      rw [hg]
      exact Submodule.starProjection_topologicalClosure_apply_comm (hW _)
        ((hsa (R.symm g)).adjoint_eq.symm ▸ hW _) v
  have hz₁ : z = 1 := by
    have h₁ := DFunLike.congr_fun hz x
    rw [Submodule.starProjection_eq_self_iff.2 hxW, smul_apply, one_apply_eq_self] at h₁
    have hx₀ : x ≠ 0 := by rintro rfl; simp at hx
    exact smul_left_injective ℂ hx₀ (by simpa using h₁.symm)
  change Dense (W : Set F₂)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro v _
  rw [← Submodule.starProjection_eq_self_iff, hz, hz₁, one_smul, one_apply_eq_self]

variable {ι : Type*} (e : HilbertBasis ι ℂ h)

private theorem isAnnihilatorFamily : IsAnnihilatorFamily fun i ↦
    fieldAnnihilation (c₂ ∘ₗ R.toLinearIsometry.toLinearMap) (e i) := by
  classical
  obtain ⟨hsa, hsq⟩ := field_comp_isometry hc₂.isSelfAdjoint hc₂.mul_self R.toLinearIsometry
  refine ⟨fun i j ↦ fieldAnnihilation_anticomm hsq _ _, fun i ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    rw [adjoint_fieldAnnihilation hsa, fieldAnnihilation_mul_fieldCreation_add hsq,
      orthonormal_iff_ite.1 e.orthonormal]
  · simp
  · simp [hij]

/-- The annihilation part of `c₂ ∘ R` at `f` maps the vacuum to a vector of half the norm of the
defect `R f + i R (i f)`. `db: field-annihilation` -/
theorem norm_fieldAnnihilation_comp_vacuum (f : h) :
    ‖fieldAnnihilation (c₂ ∘ₗ R.toLinearIsometry.toLinearMap) f Ω₂‖ =
      2⁻¹ * ‖R f + I • R (I • f)‖ := by
  have h₁ := hc₂.annihilate (R (I • f))
  have h₂ : c₂ (I • R (I • f)) Ω₂ = I • c₂ (R (I • f)) Ω₂ := by
    have := congrArg (I • ·) h₁
    simp only [smul_add, smul_smul, I_mul_I, smul_zero, neg_one_smul] at this
    exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)).symm
  have h₃ : fieldAnnihilation (c₂ ∘ₗ R.toLinearIsometry.toLinearMap) f Ω₂ =
      (2⁻¹ : ℂ) • c₂ (R f + I • R (I • f)) Ω₂ := by
    rw [map_add, add_apply, h₂]
    rfl
  rw [h₃, norm_smul, norm_field_apply hc₂.isSelfAdjoint hc₂.mul_self, hc₂.norm_vacuum]
  simp

/-- A unit vector that the annihilation parts of `c₂ ∘ R` at a Hilbert basis map to zero is the
image of the vacuum under an implementer of `R`. `db: fock-representation` -/
theorem exists_implementer_of_vacuum (hc : IsFockRep c Ω) {x : F₂} (hx : ‖x‖ = 1)
    (hb : ∀ i, fieldAnnihilation (c₂ ∘ₗ R.toLinearIsometry.toLinearMap) (e i) x = 0) :
    ∃ V : F ≃ₗᵢ[ℂ] F₂, V Ω = x ∧ ∀ f y, V (c f y) = c₂ (R f) (V y) := by
  obtain ⟨hsa, hsq⟩ := field_comp_isometry hc₂.isSelfAdjoint hc₂.mul_self R.toLinearIsometry
  have hd : Dense (Submodule.span ℂ (Set.range e) : Set h) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 e.dense_span
  have hb' : ∀ f, fieldAnnihilation (c₂ ∘ₗ R.toLinearIsometry.toLinearMap) f x = 0 := by
    refine hd.induction (fun f hf ↦ ?_)
      (isClosed_eq ((continuous_fieldAnnihilation hsa hsq).clm_apply continuous_const)
        continuous_const)
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨i, rfl⟩ := hf; exact hb i
    | zero => simp
    | add f g _ _ hf hg => simp [hf, hg]
    | smul z f _ hf => simp [hf]
  obtain ⟨V, hV, -⟩ :=
    hc.existsUnique_equiv (hc₂.comp_equiv R hx hb') (LinearIsometryEquiv.refl ℂ h)
  exact ⟨V, hV⟩

end pullback

/-- **Shale–Stinespring**, sufficiency: a real-linear isometry `R` of `h` onto `h₂` whose defects
`R (e i) + i R (i e i)` are square summable is implemented by a unitary of the Fock spaces.
`module: shale-stinespring.exists` -/
theorem exists_implementer {h h₂ F F₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    (R : h ≃ₗᵢ[ℝ] h₂) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) :
    ∃ U : F ≃ₗᵢ[ℂ] F₂, ∀ f x, U (c f x) = c₂ (R f) (U x) := by
  have hb := hc₂.isAnnihilatorFamily R e
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.1 hR 1 one_pos
  obtain ⟨z, hz, -, hle⟩ := (hb.comp (Subtype.val_injective (p := (· ∉ S)))).exists_norm_sq_le
    (y := Ω₂) (C := 2⁻¹) fun T ↦ by
      have h₁ := hS (T.map (Function.Embedding.subtype _)) (Finset.disjoint_left.2 fun i hi ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi; exact j.2)
      rw [Finset.sum_map, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h₁
      simp only [hc₂.norm_fieldAnnihilation_comp_vacuum R, mul_pow, ← Finset.mul_sum]
      change ∑ i ∈ T, ‖R (e i) + I • R (I • e i)‖ ^ 2 < 1 at h₁
      linarith
  have hz₀ : z ≠ 0 := by
    rintro rfl
    norm_num [hc₂.norm_vacuum] at hle
  obtain ⟨x, hx, hbx⟩ := hb.exists_ne_zero S hz₀ fun i hi ↦ hz ⟨i, hi⟩
  obtain ⟨U, -, hU⟩ := hc₂.exists_implementer_of_vacuum R e hc
    (x := ((‖x‖⁻¹ : ℝ) : ℂ) • x) (by simp [norm_smul, hx]) fun i ↦ by simp [hbx i]
  exact ⟨U, hU⟩

/-- `exists_implementer` with the square sum of the defects in `[0, ∞]`.
`module: shale-stinespring.exists` -/
theorem exists_implementer_of_tsum_ne_top (hc : IsFockRep c Ω) (hc₂ : IsFockRep c₂ Ω₂)
    (R : h ≃ₗᵢ[ℝ] h₂) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hR : ∑' i, ‖R (e i) + Complex.I • R (Complex.I • e i)‖ₑ ^ 2 ≠ ∞) :
    ∃ U : F ≃ₗᵢ[ℂ] F₂, ∀ f x, U (c f x) = c₂ (R f) (U x) :=
  hc.exists_implementer hc₂ R e (by simpa using ENNReal.summable_toReal hR)

/-- The vacuum overlap of an implementer: `1 - |⟪Ω₂, U Ω⟫| ^ 2` is at most a quarter of the square
sum of the defects, which may be infinite. `module: shale-stinespring.overlap` -/
theorem one_sub_norm_inner_sq_le {h h₂ F F₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    (R : h ≃ₗᵢ[ℝ] h₂) (U : F ≃ₗᵢ[ℂ] F₂) (hU : ∀ f x, U (c f x) = c₂ (R f) (U x))
    {ι : Type*} (e : HilbertBasis ι ℂ h) :
    ENNReal.ofReal (1 - ‖inner ℂ Ω₂ (U Ω)‖ ^ 2) ≤
      4⁻¹ * ∑' i, ‖R (e i) + Complex.I • R (Complex.I • e i)‖ₑ ^ 2 := by
  by_cases htop : ∑' i, ‖R (e i) + I • R (I • e i)‖ₑ ^ 2 = ∞
  · simp [htop, ENNReal.mul_top]
  let d : ι → ℝ := fun i ↦ ‖R (e i) + I • R (I • e i)‖ ^ 2
  have hd₀ (i) : 0 ≤ d i := sq_nonneg _
  have hs : Summable d := by simpa using ENNReal.summable_toReal htop
  have hd : ∑' i, ‖R (e i) + I • R (I • e i)‖ₑ ^ 2 = ∑' i, ENNReal.ofReal (d i) :=
    tsum_congr fun i ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hd, ← ENNReal.ofReal_tsum_of_nonneg hd₀ hs,
    show (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal 4⁻¹ by rw [ENNReal.ofReal_inv_of_pos] <;> norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨z, hz, hz', hle⟩ := (hc₂.isAnnihilatorFamily R e).exists_norm_sq_le
    (y := Ω₂) (C := 4⁻¹ * ∑' i, d i) fun S ↦ by
      simp only [hc₂.norm_fieldAnnihilation_comp_vacuum R, mul_pow, ← Finset.mul_sum]
      have := hs.sum_le_tsum S fun i _ ↦ hd₀ i
      norm_num
      linarith
  have hU₁ : ‖U Ω‖ = 1 := by rw [U.norm_map, hc.norm_vacuum]
  have hU₀ (i) : fieldAnnihilation (c₂ ∘ₗ R.toLinearIsometry.toLinearMap) (e i) (U Ω) = 0 := by
    have := congrArg U (hc.fieldAnnihilation_vacuum (e i))
    simpa [fieldAnnihilation, hU] using this
  -- the common kernel is the line of `U Ω`
  obtain ⟨w, hw⟩ : ∃ w : ℂ, z = w • U Ω := by
    by_cases hz₀ : z = 0
    · exact ⟨0, by simp [hz₀]⟩
    obtain ⟨V, hVΩ, hV⟩ := hc₂.exists_implementer_of_vacuum R e hc
      (x := ((‖z‖⁻¹ : ℝ) : ℂ) • z) (by simp [norm_smul, hz₀]) fun i ↦ by simp [hz i]
    obtain ⟨w, -, hw⟩ := hc.exists_eq_smul_of_implements hU hV
    refine ⟨‖z‖ * w, ?_⟩
    rw [mul_smul, ← hw, hVΩ, smul_smul]
    simp [hz₀]
  have hn : ‖z‖ = ‖inner ℂ Ω₂ (U Ω)‖ := by
    rw [norm_inner_symm, ← hz' _ hU₀, hw, inner_smul_right, inner_self_eq_norm_sq_to_K, hU₁,
      norm_smul, hU₁]
    simp
  rw [hc₂.norm_vacuum, hn] at hle
  linarith

end CftAnyons.IsFockRep
