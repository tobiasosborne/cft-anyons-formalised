/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SpectralSubspace
public import CftAnyons.ForMathlib.EffectCompression
public import CftAnyons.ForMathlib.IsometryCompression
public import CftAnyons.ForMathlib.LoewnerForm
public import CftAnyons.ForMathlib.DiagonalBounds
public import CftAnyons.ForMathlib.ProjectionCoefficients
public import CftAnyons.Results.Carrier.PolarIsometry

/-! # The polar inclusion into the perturbed low band -/

@[expose] public section

open ContinuousLinearMap Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

variable {𝒟 𝒱 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
  [FiniteDimensional ℂ 𝒟] [NormedAddCommGroup 𝒱] [InnerProductSpace ℂ 𝒱]
  [FiniteDimensional ℂ 𝒱]

private theorem spectral_projection_basis (A : 𝒟 →L[ℂ] 𝒟) (hA : IsSelfAdjoint A) (a : ℝ)
    (i : Fin (finrank ℂ 𝒟)) :
    (spectralSubspaceLE A a).starProjection (hA.isSymmetric.eigenvectorBasis rfl i) =
      if hA.isSymmetric.eigenvalues rfl i ≤ a then
        hA.isSymmetric.eigenvectorBasis rfl i else 0 := by
  split_ifs with hi
  · exact Submodule.starProjection_eq_self_iff.2
      ((eigenvectorBasis_mem_spectralSubspaceLE_iff hA.isSymmetric rfl).2 hi)
  · apply (Submodule.starProjection_apply_eq_zero_iff _).2
    rw [mem_orthogonal_spectralSubspaceLE_iff hA.isSymmetric rfl]
    intro j hj
    have hij : i ≠ j := by rintro rfl; exact hi hj
    simp [OrthonormalBasis.repr_self, Ne.symm hij]

private theorem form_comp_projection (A Q : 𝒟 →L[ℂ] 𝒟) (hQ : IsStarProjection Q) (x : 𝒟) :
    RCLike.re ⟪x, (Q ∘L A ∘L Q) x⟫_ℂ = RCLike.re ⟪Q x, A (Q x)⟫_ℂ := by
  rw [comp_apply, comp_apply, ← adjoint_inner_left, hQ.isSelfAdjoint.adjoint_eq]

private theorem form_gap_at (A Q : 𝒟 →L[ℂ] 𝒟) (hQ : IsStarProjection Q) {a : ℝ}
    (h : a • Q ≤ Q ∘L A ∘L Q) (x : 𝒟) :
    a * ‖Q x‖ ^ 2 ≤ RCLike.re ⟪Q x, A (Q x)⟫_ℂ := by
  have h := re_inner_le_of_le h x
  change RCLike.re ⟪x, (a • Q) x⟫_ℂ ≤ RCLike.re ⟪x, (Q ∘L A ∘L Q) x⟫_ℂ at h
  simpa only [re_inner_real_smul_apply, show RCLike.re ⟪x, Q x⟫_ℂ = ‖Q x‖ ^ 2 from
    re_inner_apply_of_isStarProjection hQ x, form_comp_projection A Q hQ] using h

private theorem abs_form_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (x : E) :
    |RCLike.re ⟪x, A x⟫_ℂ| ≤ ‖A‖ * ‖x‖ ^ 2 := by
  calc
    _ ≤ ‖⟪x, A x⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

/-- The polar isometry into the perturbed low band and its compression bounds.
`module: program-polar-step.main` -/
theorem exists_program_polar_step
    {𝒟 𝒱 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [FiniteDimensional ℂ 𝒟]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℂ 𝒱] [FiniteDimensional ℂ 𝒱] (L : 𝒱 →L[ℂ] 𝒟) (hL : L†
    ∘L L = 1) (A₀ R : 𝒟 →L[ℂ] 𝒟) (D₀ : 𝒱 →L[ℂ] 𝒱) (hA₀ : IsSelfAdjoint A₀) (hR : IsSelfAdjoint R)
    (hD₀ : IsSelfAdjoint D₀) (s η c : ℝ) (hc : 0 < c) (hs : ‖D₀‖ ≤ s) (hη : ‖R‖ ≤ η) (hcs : 8 * (s +
    η) ≤ c) (hA₀L : A₀ ∘L L = L ∘L D₀) (hgap : c • (1 - L ∘L L†) ≤ (1 - L ∘L L†) ∘L A₀ ∘L (1 - L ∘L
    L†)) :
    let Q := (spectralSubspaceLE (A₀ + R) (c / 2)).starProjection
    let V := polarIsometry L Q
    V† ∘L V = 1 ∧ V ∘L V† = Q ∧ Commute (A₀ + R) Q ∧ (c / 2) • (1 - Q) ≤ (1 - Q) ∘L (A₀ + R) ∘L (1 -
      Q) ∧ ‖V - L‖ ≤ 6 * η / c ∧ ‖V† ∘L (A₀ + R) ∘L V - D₀‖ ≤ 5 * η := by
  classical
  dsimp only
  set A := A₀ + R
  set Q := (spectralSubspaceLE A (c / 2)).starProjection
  set V := polarIsometry L Q
  have hs₀ := (norm_nonneg D₀).trans hs
  have hη₀ := (norm_nonneg R).trans hη
  have hLnorm := norm_le_one_of_adjoint_comp_self hL
  have hA : IsSelfAdjoint A := hA₀.add hR
  have hQ : IsStarProjection Q := isStarProjection_starProjection
  have hQ' : IsStarProjection (1 - Q) := hQ.one_sub
  let b := hA.isSymmetric.eigenvectorBasis (n := finrank ℂ 𝒟) rfl
  let e : Fin (finrank ℂ 𝒟) → ℝ := hA.isSymmetric.eigenvalues rfl
  have hb (i) : A (b i) = (e i : ℂ) • b i := hA.isSymmetric.apply_eigenvectorBasis rfl i
  have hQb (i) : Q (b i) = if e i ≤ c / 2 then b i else 0 :=
    spectral_projection_basis A hA (c / 2) i
  have hQA : Commute A Q := by
    unfold Commute SemiconjBy
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    change A (Q (b i)) = Q (A (b i))
    rw [hb, map_smul, hQb]
    split_ifs <;> simp [hb]
  have hhigh : (c / 2) • (1 - Q) ≤ (1 - Q) ∘L A ∘L (1 - Q) := by
    rw [ContinuousLinearMap.le_def]
    refine b.isPositive_of_apply_eq_smul _ (fun i ↦ if e i ≤ c / 2 then 0 else e i - c / 2)
      (fun i ↦ by
        split_ifs with hi
        · exact le_rfl
        · exact sub_nonneg.mpr (le_of_lt (lt_of_not_ge hi))) ?_
    intro i
    have hb' (v : 𝒟) : (1 - Q) v = v - Q v := by rw [sub_apply, one_apply_eq_self]
    by_cases hi : e i ≤ c / 2
    · simp [comp_apply, hb' (b i), hQb, hi]
    · have hq : (1 - Q) (b i) = b i := by simp [hb', hQb, hi]
      simp only [sub_apply, comp_apply, smul_apply, hq, hb, map_smul, ite_eq_right hi]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← sub_smul, Complex.ofReal_sub]
      rfl
  have hlow (y : 𝒟) (hy : Q y = y) : RCLike.re ⟪y, A y⟫_ℂ ≤ (c / 2) * ‖y‖ ^ 2 := by
    have h : Q ∘L A ∘L Q ≤ (c / 2) • Q := by
      rw [ContinuousLinearMap.le_def]
      refine b.isPositive_of_apply_eq_smul _ (fun i ↦ if e i ≤ c / 2 then c / 2 - e i else 0)
        (fun i ↦ by split_ifs with hi <;> simp [sub_nonneg, hi]) ?_
      intro i
      by_cases hi : e i ≤ c / 2
      · have hq : Q (b i) = b i := by simp [hQb, hi]
        simp only [sub_apply, comp_apply, smul_apply, hq, hb, map_smul, ite_eq_left hi]
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← sub_smul, Complex.ofReal_sub]
        rfl
      · simp [comp_apply, hQb, hi]
    have h := re_inner_le_of_le h y
    change RCLike.re ⟪y, (Q ∘L A ∘L Q) y⟫_ℂ ≤ RCLike.re ⟪y, ((c / 2) • Q) y⟫_ℂ at h
    simpa only [re_inner_real_smul_apply, hy, form_comp_projection A Q hQ,
      inner_self_eq_norm_sq] using h
  set P := L ∘L L†
  let P' : 𝒟 →L[ℂ] 𝒟 := 1 - P
  have hP : IsStarProjection P := by
    constructor
    · change P ∘L P = P
      simp [P, comp_assoc, ← comp_assoc (L†) L (L†), hL, one_def]
    · simp [IsSelfAdjoint, star_eq_adjoint, P, adjoint_comp]
  have hP' : IsStarProjection P' := hP.one_sub
  have hLA₀ : L† ∘L A₀ = D₀ ∘L L† := by
    simpa [adjoint_comp, hA₀.adjoint_eq, hD₀.adjoint_eq] using
      congrArg ContinuousLinearMap.adjoint hA₀L
  have hA₀P : A₀ ∘L P = P ∘L A₀ := by
    simp only [P, ← comp_assoc A₀, hA₀L, comp_assoc, hLA₀]
  have hdecomp : A₀ = L ∘L D₀ ∘L L† + P' ∘L A₀ ∘L P' := by
    have h : A₀ ∘L P = L ∘L D₀ ∘L L† := by
      change A₀ ∘L (L ∘L L†) = _
      rw [← comp_assoc, hA₀L, comp_assoc]
    have hcomm : Commute A₀ P := hA₀P
    rw [← h]
    change A₀ = A₀ * P + (1 - P) * A₀ * (1 - P)
    calc
      A₀ = A₀ * (P + (1 - P)) := by rw [add_sub_cancel, mul_one]
      _ = A₀ * P + A₀ * (1 - P) * (1 - P) := by
        rw [mul_add, mul_assoc A₀, hP'.isIdempotentElem.eq]
      _ = _ := by rw [(Commute.sub_right (Commute.one_right A₀) hcomm).eq]
  have hglobal (y : 𝒟) : -(s + η) * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, A y⟫_ℂ := by
    have hD := (abs_le.mp (abs_form_le D₀ ((L†) y))).1
    have hL' : ‖(L†) y‖ ≤ ‖y‖ := by
      simpa only [one_mul] using (L†).le_of_opNorm_le (c := 1)
        (by simpa only [LinearIsometryEquiv.norm_map] using hLnorm) y
    have hDn : ‖D₀‖ * ‖(L†) y‖ ^ 2 ≤ s * ‖y‖ ^ 2 := by gcongr
    have hnonneg : 0 ≤ RCLike.re ⟪P' y, A₀ (P' y)⟫_ℂ := by
      exact (by positivity : 0 ≤ c * ‖P' y‖ ^ 2).trans (form_gap_at A₀ P' hP' hgap y)
    have hR' := (abs_le.mp (abs_form_le R y)).1
    have hRn : ‖R‖ * ‖y‖ ^ 2 ≤ η * ‖y‖ ^ 2 := by gcongr
    rw [show A = A₀ + R from rfl, hdecomp]
    simp only [add_apply, inner_add_right, map_add]
    rw [form_comp_projection A₀ P' hP', comp_apply, comp_apply, ← adjoint_inner_left]
    linarith
  have hAQ : ‖A ∘L Q‖ ≤ c / 2 := by
    refine b.opNorm_le_of_diagonal (t := fun i ↦ if e i ≤ c / 2 then (e i : ℂ) else 0)
      ?_ (by positivity) ?_
    · intro i
      rw [comp_apply, hQb]
      split_ifs <;> simp [hb]
    · intro i
      split_ifs with hi
      · have hv := hglobal (b i)
        simp only [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one, one_pow,
          RCLike.ofReal_one, mul_one, RCLike.re_eq_complex_re, Complex.ofReal_re] at hv
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      · simpa using (by positivity : 0 ≤ c / 2)
  set W := (1 - Q) ∘L L
  have hAW : A ∘L W = W ∘L D₀ + (1 - Q) ∘L R ∘L L := by
    have h : A ∘L (1 - Q) = (1 - Q) ∘L A :=
      (Commute.sub_right (Commute.one_right A) hQA).eq
    have hAL : A ∘L L = L ∘L D₀ + R ∘L L := by
      rw [show A = A₀ + R from rfl, add_comp, hA₀L]
    rw [show W = (1 - Q) ∘L L from rfl, ← comp_assoc A, h, comp_assoc, hAL, comp_add, comp_assoc]
  have hlo : (c / 2) * ‖W‖ ≤ ‖A ∘L W‖ := by
    have hpoint (x : 𝒱) : (c / 2) * ‖W x‖ ≤ ‖A (W x)‖ := by
      by_cases hx : W x = 0
      · simp [hx]
      · have h := (form_gap_at A (1 - Q) hQ' hhigh (L x)).trans (re_inner_le_norm _ _)
        change (c / 2) * ‖W x‖ ^ 2 ≤ ‖W x‖ * ‖A (W x)‖ at h
        exact le_of_mul_le_mul_left (by nlinarith only [h]) (norm_pos_iff.mpr hx)
    have hnorm := ((c / 2) • W).opNorm_le_bound (norm_nonneg (A ∘L W)) fun x ↦ by
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (hpoint x).trans ((A ∘L W).le_opNorm x)
    simpa only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c / 2)] using hnorm
  have hRnorm : ‖(1 - Q) ∘L R ∘L L‖ ≤ η :=
    (opNorm_comp_le _ _).trans <| by
      have h := (opNorm_comp_le R L).trans (mul_le_of_le_one_right (norm_nonneg _) hLnorm)
      exact (mul_le_of_le_one_left (norm_nonneg _) hQ'.norm_le).trans (h.trans hη)
  have hineq : (c / 2) * ‖W‖ ≤ s * ‖W‖ + η := by
    refine hlo.trans ?_
    rw [hAW]
    exact (norm_add_le _ _).trans (add_le_add
      ((opNorm_comp_le _ _).trans (by rw [mul_comm]; gcongr)) hRnorm)
  have hε : 0 ≤ 8 * η / (3 * c) := by positivity
  have hε' : 8 * η / (3 * c) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hW : ‖W‖ ≤ 8 * η / (3 * c) := by
    rw [le_div_iff₀ (by positivity)]
    have : (3 * c / 8) * ‖W‖ ≤ (c / 2 - s) * ‖W‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have hQLinj : Function.Injective (Q ∘L L) := by
    apply (Q ∘L L).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change Q (L x) = 0 at hx
    have hxW : W x = L x := by simp [W, hx]
    have h := W.le_of_opNorm_le (hW.trans hε') x
    rw [hxW, L.norm_map_iff_adjoint_comp_self.2 hL] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg x])
  have hQLrank : finrank ℂ 𝒱 ≤ finrank ℂ Q.range := by
    let F : 𝒱 →ₗ[ℂ] Q.range := (Q ∘L L).toLinearMap.codRestrict _ fun x ↦ ⟨L x, rfl⟩
    exact LinearMap.finrank_le_finrank_of_injective (f := F)
      (fun x y h ↦ hQLinj (congrArg (fun z : Q.range ↦ (z : 𝒟)) h))
  have hLrank : finrank ℂ Q.range ≤ finrank ℂ 𝒱 := by
    let F : Q.range →ₗ[ℂ] 𝒱 := (L†).toLinearMap.comp Q.range.subtype
    refine LinearMap.finrank_le_finrank_of_injective (f := F) (LinearMap.ker_eq_bot.mp ?_)
    rw [LinearMap.ker_eq_bot']
    intro y hy
    change (L†) (y : 𝒟) = 0 at hy
    have hyQ : Q (y : 𝒟) = y := by
      obtain ⟨x, hx⟩ := y.property
      rw [← hx]
      exact DFunLike.congr_fun hQ.isIdempotentElem.eq x
    have hyP : P' (y : 𝒟) = y := by simp [P', P, hy]
    have h₁ := form_gap_at A₀ P' hP' hgap (y : 𝒟)
    rw [hyP] at h₁
    have h₂ := hlow (y : 𝒟) hyQ
    have h₃ := (abs_le.mp (abs_form_le R (y : 𝒟))).1
    have h₄ : ‖R‖ * ‖(y : 𝒟)‖ ^ 2 ≤ η * ‖(y : 𝒟)‖ ^ 2 := by gcongr
    change RCLike.re ⟪(y : 𝒟), (A₀ + R) y⟫_ℂ ≤ _ at h₂
    simp only [add_apply, inner_add_right, map_add] at h₂
    apply Subtype.ext
    apply norm_eq_zero.mp
    by_contra hy₀
    have : 0 < (c / 2 - η) * ‖(y : 𝒟)‖ ^ 2 := mul_pos (by linarith)
      (sq_pos_of_ne_zero hy₀)
    linarith
  have hV := adjoint_comp_polarIsometry L hL Q hQ _ hε hε' hW
  have hVQ := polarIsometry_comp_adjoint L hL Q hQ _ hε hε' hW (le_antisymm hLrank hQLrank)
  have hVclose := (norm_polarIsometry_sub_le L hL Q hQ _ hε hε' hW).1.trans
    (norm_polarIsometry_sub_le L hL Q hQ _ hε hε' hW).2
  have hVclose' : ‖V - L‖ ≤ 6 * η / c := hVclose.trans (by
    have he : 2 * (8 * η / (3 * c)) = (16 * η / 3) / c := by ring
    rw [he, div_le_div_iff_of_pos_right hc]
    linarith)
  refine ⟨hV, hVQ, hQA, hhigh, hVclose', ?_⟩
  have hVnorm := norm_le_one_of_adjoint_comp_self hV
  have hAV : ‖A ∘L V‖ ≤ c / 2 := by
    calc
      ‖A ∘L V‖ = ‖(A ∘L Q) ∘L V‖ := by rw [comp_assoc, comp_polarIsometry L Q hQ]
      _ ≤ ‖A ∘L Q‖ * ‖V‖ := opNorm_comp_le _ _
      _ ≤ _ := (mul_le_of_le_one_right (norm_nonneg _) hVnorm).trans hAQ
  have hsplit : V† ∘L A ∘L V - D₀ =
      (V - L)† ∘L (A ∘L V) + L† ∘L (R ∘L V) + D₀ ∘L (L† ∘L (V - L)) := by
    have h : D₀ ∘L (L† ∘L L) = D₀ := by simp [hL, one_def]
    have hAVL : L† ∘L (A ∘L V) = D₀ ∘L (L† ∘L V) + L† ∘L (R ∘L V) := by
      rw [show A = A₀ + R from rfl, add_comp, comp_add, ← comp_assoc (L†) A₀, hLA₀, comp_assoc]
    simp only [map_sub, sub_comp, comp_sub, hAVL, h]
    abel
  have h₁ : ‖(V - L)† ∘L (A ∘L V)‖ ≤ ‖V - L‖ * (c / 2) := by
    refine (opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
  have h₂ : ‖L† ∘L (R ∘L V)‖ ≤ η := by
    refine (opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) hLnorm).trans <|
      (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hVnorm).trans hη)
  have h₃ : ‖D₀ ∘L (L† ∘L (V - L))‖ ≤ s * ‖V - L‖ := by
    refine (opNorm_comp_le _ _).trans ?_
    gcongr
    refine (opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hLnorm
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_))
  have hbnd : (c / 2 + s) * ‖V - L‖ ≤ (5 * c / 8) * (6 * η / c) :=
    mul_le_mul (by linarith) hVclose' (norm_nonneg _) (by positivity)
  have hcanc : (5 * c / 8) * (6 * η / c) = 15 * η / 4 := by field_simp; ring
  linarith

end CftAnyons
