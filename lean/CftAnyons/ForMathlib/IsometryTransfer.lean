/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.IsometryExtension
public import CftAnyons.ForMathlib.OperatorExponential

/-!
# Transfer of operator estimates along contractions and subspaces

Bounds for operators that live on a subspace of a finite-dimensional Hilbert space, and the transfer
of intertwining estimates from the large space to a smaller one.

## Main results

* `ContinuousLinearMap.neg_smul_proj_le`: lower bounds relative to a projection.
* `ContinuousLinearMap.norm_comp_sub_comp_le`: almost intertwiners compose with intertwiners.
* `ContinuousLinearMap.exists_linearIsometry_band`: a band isometry in terms of matrix elements.
* `ContinuousLinearMap.trace_exp_sub_finrank`: the heat trace of an operator on a subspace.
-/

@[expose] public section

open Module
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {S T G : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- The adjoint of the inclusion of a subspace is a left inverse of it. -/
theorem adjoint_subtypeL_comp_subtypeL (A : Submodule ℂ S) :
    (adjoint A.subtypeL : S →L[ℂ] A) ∘L A.subtypeL = 1 := by
  rw [Submodule.adjoint_subtypeL]
  ext x
  simp

/-- The adjoint of the inclusion of a subspace is a contraction. -/
theorem opNorm_adjoint_subtypeL_le (A : Submodule ℂ S) :
    ‖(adjoint A.subtypeL : S →L[ℂ] A)‖ ≤ 1 := by
  rw [Submodule.adjoint_subtypeL]
  exact A.orthogonalProjectionOnto_norm_le

omit [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] [FiniteDimensional ℂ G] in
/-- The composition of two contractions is a contraction. -/
theorem opNorm_comp_le_one {A : S →L[ℂ] G} {B : T →L[ℂ] S} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) : ‖A ∘L B‖ ≤ 1 :=
  (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans hB)

/-- The inclusion of a subspace times its adjoint is a self-adjoint idempotent. -/
theorem subtypeL_comp_adjoint_subtypeL (A : Submodule ℂ S) :
    let P : S →L[ℂ] S := A.subtypeL ∘L adjoint A.subtypeL
    adjoint P = P ∧ P ∘L P = P := by
  intro P
  refine ⟨by simp only [P, adjoint_comp, adjoint_adjoint], ?_⟩
  calc P ∘L P = A.subtypeL ∘L (adjoint A.subtypeL ∘L A.subtypeL) ∘L adjoint A.subtypeL := rfl
    _ = P := by rw [adjoint_subtypeL_comp_subtypeL]; rfl

omit [FiniteDimensional ℂ S] in
/-- The scalar lower bounds of an operator are ordered. -/
theorem neg_smul_one_mono {a b : ℝ} (h : a ≤ b) : -b • (1 : S →L[ℂ] S) ≤ -a • 1 := by
  rw [ContinuousLinearMap.le_def]
  have h' := isPositive_one.smul_of_nonneg (E := S) (𝕜 := ℂ) (c := ((b - a : ℝ) : ℂ))
    (by exact_mod_cast sub_nonneg.2 h)
  convert h' using 1
  ext x
  simp [sub_smul]
  abel

/-- An operator with `A† A = 1` is a contraction. -/
theorem opNorm_le_one_of_adjoint_comp {A : S →L[ℂ] G} (h : adjoint A ∘L A = 1) :
    ‖A‖ ≤ 1 :=
  A.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul, (norm_map_iff_adjoint_comp_self A).2 h x]

/-- A lower bound `-c` of an operator that lives on the range of a projection `P` improves to
`-c P`. -/
theorem neg_smul_proj_le {P Q : S →L[ℂ] S} {c : ℝ} (hPa : adjoint P = P)
    (hPP : P ∘L P = P) (hPQ : P ∘L Q = Q) (hQP : Q ∘L P = Q) (h : -c • 1 ≤ Q) :
    -c • P ≤ Q := by
  rw [ContinuousLinearMap.le_def] at h ⊢
  have h' := h.conj_adjoint P
  have h₃ : P ∘L (Q - -c • 1) ∘L P = P ∘L Q ∘L P + c • (P ∘L P) := by
    ext x
    simp
  rw [hPa, h₃, hPP, hQP, hPQ] at h'
  rwa [neg_smul, sub_neg_eq_add]

omit [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] [FiniteDimensional ℂ G] in
/-- If `V` almost intertwines `M` and `A`, and the contraction `E` intertwines `A` and `B`, then
`V E` almost intertwines `M` and `B`. -/
theorem norm_comp_sub_comp_le {V : S →L[ℂ] G} {E : T →L[ℂ] S} {A : S →L[ℂ] S}
    {B : T →L[ℂ] T} {M : G →L[ℂ] G} {ε : ℝ} (hE : ‖E‖ ≤ 1) (hAE : A ∘L E = E ∘L B)
    (h : ‖M ∘L V - V ∘L A‖ ≤ ε) : ‖M ∘L (V ∘L E) - (V ∘L E) ∘L B‖ ≤ ε := by
  have h' : M ∘L (V ∘L E) - (V ∘L E) ∘L B = (M ∘L V - V ∘L A) ∘L E := by
    rw [comp_assoc V, ← hAE, sub_comp, comp_assoc, comp_assoc]
  rw [h']
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hE).trans h)

omit [FiniteDimensional ℂ T] in
/-- An isometry `W` of a subspace `Y` whose range projection commutes with `H`, read on an equal
subspace `X` and in terms of matrix elements. -/
theorem exists_linearIsometry_band {X Y : Submodule ℂ S} (hYX : Y = X) {Q : S →L[ℂ] S}
    {H : G →L[ℂ] G} {E : T →L[ℂ] S} (hE : ‖E‖ ≤ 1) {W Φ : Y →L[ℂ] G} {ε a : ℝ}
    (hW : adjoint W ∘L W = 1) (hcomm : Commute H (W ∘L adjoint W))
    (hnear : ‖W - (Φ ∘L adjoint Y.subtypeL) ∘L Y.subtypeL‖ ≤ ε)
    (hcompr : ‖adjoint W ∘L H ∘L W - adjoint Y.subtypeL ∘L Q ∘L Y.subtypeL‖ ≤ ε)
    (hgap : ∀ x ∈ W.rangeᗮ, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H x⟫_ℂ) :
    ∃ W' : X →ₗᵢ[ℂ] G, (∀ x, H (W' x) ∈ LinearMap.range W'.toLinearMap) ∧
      ‖W'.toContinuousLinearMap ∘L X.orthogonalProjectionOnto ∘L E -
        Φ ∘L adjoint Y.subtypeL ∘L E‖ ≤ ε ∧
      (∀ x y : X, ‖⟪W' x, H (W' y)⟫_ℂ - ⟪(x : S), Q y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) ∧
      ∀ x ∈ (LinearMap.range W'.toLinearMap)ᗮ, a * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  subst hYX
  refine ⟨⟨W.toLinearMap, (norm_map_iff_adjoint_comp_self W).2 hW⟩, fun x ↦ ?_, ?_, fun x y ↦ ?_,
    hgap⟩
  · refine ⟨adjoint W (H (W x)), ?_⟩
    have h₁ : adjoint W (W x) = x := congr($hW x)
    have h₂ : H (W (adjoint W (W x))) = W (adjoint W (H (W x))) := congr($(hcomm.eq) (W x))
    exact h₂.symm.trans (by rw [h₁]; rfl)
  · have hJ := adjoint_subtypeL_comp_subtypeL Y
    have h : W ∘L Y.orthogonalProjectionOnto ∘L E - Φ ∘L adjoint Y.subtypeL ∘L E =
        (W - (Φ ∘L adjoint Y.subtypeL) ∘L Y.subtypeL) ∘L Y.orthogonalProjectionOnto ∘L E := by
      rw [comp_assoc Φ, hJ, Submodule.adjoint_subtypeL, sub_comp]
      rfl
    refine (congrArg _ h).trans_le ((opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans hnear))
    exact opNorm_comp_le_one Y.orthogonalProjectionOnto_norm_le hE
  · have h : ⟪W x, H (W y)⟫_ℂ - ⟪(x : S), Q y⟫_ℂ =
        ⟪x, (adjoint W ∘L H ∘L W - adjoint Y.subtypeL ∘L Q ∘L Y.subtypeL) y⟫_ℂ := by
      rw [sub_apply, inner_sub_right]
      simp only [comp_apply, adjoint_inner_right]
      rfl
    refine (congrArg _ h).trans_le ((norm_inner_le_norm _ _).trans ?_)
    calc _ ≤ ‖x‖ * (ε * ‖y‖) := by
          gcongr
          exact le_of_opNorm_le _ hcompr _
      _ = ε * ‖x‖ * ‖y‖ := by ring

/-- The heat trace of an operator that lives on a subspace, less the dimension of the complement, is
the heat trace on the subspace. -/
theorem trace_exp_sub_finrank (A : Submodule ℂ S) (Q : S →L[ℂ] S) (a : ℝ)
    (hQ : Q ∘L (A.subtypeL ∘L A.orthogonalProjectionOnto) = Q) :
    (LinearMap.trace ℂ S (NormedSpace.exp (a • Q) : S →L[ℂ] S)).re -
      ((finrank ℂ S : ℝ) - finrank ℂ A) =
    (LinearMap.trace ℂ S ((A.subtypeL ∘L A.orthogonalProjectionOnto) ∘L
      NormedSpace.exp (a • Q) : S →L[ℂ] S)).re := by
  let P : S →L[ℂ] S := A.subtypeL ∘L A.orthogonalProjectionOnto
  have h₁ : NormedSpace.exp (a • Q) ∘L (1 - P) = 1 - P := by
    have h := exp_comp_eq_comp_exp (A := a • Q) (B := (0 : S →L[ℂ] S)) (W := 1 - P) (by
      have hQ' : (a • Q) ∘L P = a • Q := by rw [smul_comp, hQ]
      rw [comp_sub, hQ', comp_zero, one_def, comp_id, sub_self])
    rw [h, NormedSpace.exp_zero]
    rfl
  have h₂ : NormedSpace.exp (a • Q) = NormedSpace.exp (a • Q) ∘L P + (1 - P) := by
    rw [← h₁]
    ext x
    simp
  have h₃ : LinearMap.trace ℂ S (P : S →L[ℂ] S) = finrank ℂ A := by
    have h := trace_comp_comp_adjoint (adjoint_subtypeL_comp_subtypeL A) 1
    rw [Submodule.adjoint_subtypeL] at h
    refine (congrArg _ ?_).trans (h.trans (LinearMap.trace_one ℂ A))
    rfl
  have h₄ : LinearMap.trace ℂ S (NormedSpace.exp (a • Q) ∘L P : S →L[ℂ] S) =
      LinearMap.trace ℂ S (P ∘L NormedSpace.exp (a • Q) : S →L[ℂ] S) :=
    LinearMap.trace_mul_comm ℂ _ _
  conv_lhs => rw [h₂]
  rw [toLinearMap_add, toLinearMap_sub, map_add, map_sub, h₃, h₄, toLinearMap_one,
    LinearMap.trace_one]
  simp [P]

end ContinuousLinearMap
