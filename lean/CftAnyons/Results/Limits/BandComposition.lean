/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BandApproximation
import CftAnyons.ForMathlib.IntertwiningIsometry
import CftAnyons.Results.Limits.BottomBand

/-!
# A low band of a low band

If `h` has the energy `Λ` as a low band and `Λ` has the energy `K` as a low band, then `h` has the
energy `K` as a low band. The isometries `B₁` and `B₂` of the two bands need not compose, because
the range of `B₂` is invariant under `Λ` and not under the compression `Λ' = B₁† h B₁`. The first
order of the band expansion, applied to the part of `Λ` off its band and the correction that leads
to `Λ'`, gives an isometry `C` onto a low band of `Λ'`. Then `B₁ C` is the isometry for `h`.

## Main results

* `CftAnyons.IsBandApproximation.trans`: `module: band-composition.main`.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

section Compression

variable {X Y E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem adjoint_comp_self (B : X →ₗᵢ[ℂ] E) :
    adjoint B.toContinuousLinearMap ∘L B.toContinuousLinearMap = 1 :=
  (norm_map_iff_adjoint_comp_self _).1 B.norm_map

/-- Step <1>1: an operator with an invariant range of an isometry is intertwined with its
compression. -/
private theorem comp_eq_comp_compression {h : E →L[ℂ] E} {B : X →ₗᵢ[ℂ] E}
    (hr : ∀ x, h (B x) ∈ LinearMap.range B.toLinearMap) :
    h ∘L B.toContinuousLinearMap = B.toContinuousLinearMap ∘L
      (adjoint B.toContinuousLinearMap ∘L h ∘L B.toContinuousLinearMap) := by
  ext x
  obtain ⟨z, hz⟩ := hr x
  change B z = h (B x) at hz
  change h (B x) = B (adjoint B.toContinuousLinearMap (h (B x)))
  rw [← hz]
  exact congrArg B (DFunLike.congr_fun (adjoint_comp_self B) z).symm

private theorem isSelfAdjoint_compression {h : E →L[ℂ] E} (hh : IsSelfAdjoint h) (B : X →L[ℂ] E) :
    IsSelfAdjoint (adjoint B ∘L h ∘L B) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint, hh.adjoint_eq, comp_assoc]

private theorem norm_compression_le (B : X →ₗᵢ[ℂ] E) (T : E →L[ℂ] E) :
    ‖adjoint B.toContinuousLinearMap ∘L T ∘L B.toContinuousLinearMap‖ ≤ ‖T‖ := by
  have hB := B.norm_toContinuousLinearMap_le
  have hB' : ‖adjoint B.toContinuousLinearMap‖ ≤ 1 := (LinearIsometryEquiv.norm_map _ _).trans_le hB
  calc _ ≤ ‖adjoint B.toContinuousLinearMap‖ * (‖T‖ * ‖B.toContinuousLinearMap‖) :=
        (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
    _ ≤ 1 * (‖T‖ * 1) := by gcongr
    _ = ‖T‖ := by ring

/-- Steps <1>9 to <1>12: a band of the compression to a band is a band. -/
private theorem of_compression {h : E →L[ℂ] E} (hh : IsSelfAdjoint h) {B₁ : Y →ₗᵢ[ℂ] E}
    (hr : ∀ x, h (B₁ x) ∈ LinearMap.range B₁.toLinearMap) {g₁ : ℝ}
    (hg : ∀ y ∈ (LinearMap.range B₁.toLinearMap)ᗮ, g₁ * ‖y‖ ^ 2 ≤ (⟪y, h y⟫_ℂ).re)
    {F : X →L[ℂ] X} {J : X →L[ℂ] Y} {p q g : ℝ}
    (hb : IsBandApproximation
      (adjoint B₁.toContinuousLinearMap ∘L h ∘L B₁.toContinuousLinearMap) F J p q g) :
    IsBandApproximation h F (B₁.toContinuousLinearMap ∘L J) p q (min g₁ g) := by
  obtain ⟨C, hCr, hCp, hCq, hCg⟩ := hb
  have hi := comp_eq_comp_compression hr
  have h1 := adjoint_comp_self B₁
  set L := adjoint B₁.toContinuousLinearMap ∘L h ∘L B₁.toContinuousLinearMap
  have hB : (B₁.comp C).toContinuousLinearMap =
    B₁.toContinuousLinearMap ∘L C.toContinuousLinearMap := rfl
  refine ⟨B₁.comp C, fun x ↦ ?_, ?_, ?_, fun y hy ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hCr x
    exact ⟨z, (congrArg B₁ hz).trans (DFunLike.congr_fun hi (C x)).symm⟩
  · rw [hB, ← comp_sub]
    refine (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right
      B₁.norm_toContinuousLinearMap_le (norm_nonneg _)).trans ?_)
    rwa [one_mul]
  · rw [hB, adjoint_comp]
    exact hCq
  · have hu : adjoint B₁.toContinuousLinearMap y ∈ (LinearMap.range C.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨x, rfl⟩
      exact (adjoint_inner_right B₁.toContinuousLinearMap (C x) y).trans
        ((Submodule.mem_orthogonal _ _).1 hy _ ⟨x, rfl⟩)
    have hz : y - B₁.toContinuousLinearMap (adjoint B₁.toContinuousLinearMap y) ∈
        (LinearMap.range B₁.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨x, rfl⟩
      exact (adjoint_inner_right B₁.toContinuousLinearMap x _).symm.trans
        (by rw [adjoint_apply_sub_apply h1, inner_zero_right])
    rw [inner_apply_eq_add_of_comp_eq hh hi h1, norm_sq_eq_add_of_adjoint_comp_self h1 y,
      Complex.add_re, mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hCg _ hu))
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hg _ hz))

/-- Steps <1>2 to <1>8: an operator close to one with a low band has a low band. -/
private theorem of_norm_sub_le [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    {Λ Λ' : Y →L[ℂ] Y} {K : X →L[ℂ] X} (hΛ : IsSelfAdjoint Λ) (hΛ' : IsSelfAdjoint Λ')
    {q₁ q₂ g₂ v : ℝ} (hq₁ : ‖Λ' - Λ‖ ≤ q₁) {B : X →ₗᵢ[ℂ] Y}
    (hr : ∀ x, Λ (B x) ∈ LinearMap.range B.toLinearMap)
    (hq₂ : ‖adjoint B.toContinuousLinearMap ∘L Λ ∘L B.toContinuousLinearMap - K‖ ≤ q₂)
    (hg : ∀ y ∈ (LinearMap.range B.toLinearMap)ᗮ, g₂ * ‖y‖ ^ 2 ≤ (⟪y, Λ y⟫_ℂ).re)
    (hv : 0 < v) (hv' : ‖K‖ + q₁ + q₂ ≤ v) (hg₂ : 16 * v ≤ g₂) :
    ∃ F : X →L[ℂ] X, ‖F - K‖ ≤ q₁ + q₂ ∧ IsBandApproximation Λ' F B.toContinuousLinearMap
      (16 * v / g₂) (128 * v ^ 2 / g₂) (7 * g₂ / 8) := by
  have hi := comp_eq_comp_compression hr
  have h1 := adjoint_comp_self B
  have hs := isSelfAdjoint_compression hΛ B.toContinuousLinearMap
  have hBn := B.norm_toContinuousLinearMap_le
  have hF (T : Y →L[ℂ] Y) := norm_compression_le B T
  set B' := B.toContinuousLinearMap
  set L := adjoint B' ∘L Λ ∘L B'
  have hBn' : ‖adjoint B'‖ ≤ 1 := (LinearIsometryEquiv.norm_map _ _).trans_le hBn
  have hP : IsSelfAdjoint (B' ∘L L ∘L adjoint B') := by
    simpa only [adjoint_adjoint] using isSelfAdjoint_compression hs (adjoint B')
  have hDB : (Λ - B' ∘L L ∘L adjoint B') ∘L B' = 0 := by
    rw [sub_comp, comp_assoc, comp_assoc, h1, hi, sub_eq_zero]
    rfl
  have hgap : ∀ y ∈ (LinearMap.range B.toLinearMap)ᗮ,
      g₂ * ‖y‖ ^ 2 ≤ (⟪y, (Λ - B' ∘L L ∘L adjoint B') y⟫_ℂ).re := fun y hy ↦ by
    have h0 : adjoint B' y = 0 := ext_inner_left ℂ fun x ↦ by
      rw [adjoint_inner_right, inner_zero_right]
      exact (Submodule.mem_orthogonal _ _).1 hy _ ⟨x, rfl⟩
    have : (Λ - B' ∘L L ∘L adjoint B') y = Λ y := by
      change Λ y - B' (L (adjoint B' y)) = Λ y
      rw [h0, map_zero, map_zero, sub_zero]
    rw [this]
    exact hg y hy
  have hL : ‖L‖ ≤ ‖K‖ + q₂ := by
    linarith [norm_sub_norm_le L K]
  have hV : ‖Λ' - (Λ - B' ∘L L ∘L adjoint B')‖ ≤ v := by
    have hPn : ‖B' ∘L L ∘L adjoint B'‖ ≤ ‖L‖ :=
      calc _ ≤ ‖B'‖ * (‖L‖ * ‖adjoint B'‖) :=
            (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
        _ ≤ 1 * (‖L‖ * 1) := by gcongr
        _ = ‖L‖ := by ring
    rw [← sub_add]
    linarith [norm_add_le (Λ' - Λ) (B' ∘L L ∘L adjoint B')]
  have hg0 : 0 < g₂ := by linarith
  have hr0 : 0 < g₂ / (8 * v) := by positivity
  have hrV : g₂ / (8 * v) * ‖Λ' - (Λ - B' ∘L L ∘L adjoint B')‖ +
      (g₂ / (8 * v)) ^ 2 * ‖(0 : Y →L[ℂ] Y)‖ ≤ g₂ / 8 := by
    rw [norm_zero, mul_zero, add_zero]
    calc _ ≤ g₂ / (8 * v) * v := by gcongr
      _ = g₂ / 8 := by field_simp
  obtain ⟨F, -, hF0, hF1, -, -, -, hband⟩ := exists_band_expansion _ _ 0 (hΛ.sub hP)
    (hΛ'.sub (hΛ.sub hP)) (.zero _) B hDB hg0 hr0 hgap hrV
  have ht : 1 ≤ g₂ / (8 * v) / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith
  have hb := hband 1 one_pos ht 1
  refine ⟨F 1, ?_, ?_⟩
  · have : F 1 - K = adjoint B' ∘L (Λ' - Λ) ∘L B' + (L - K) := by
      have h2 : (Λ' - (Λ - B' ∘L L ∘L adjoint B')) ∘L B' = Λ' ∘L B' := by
        rw [sub_comp, hDB, sub_zero]
      rw [hF1, h2, sub_comp, comp_sub]
      abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add ((hF _).trans hq₁) hq₂)
  · convert hb using 1
    · simp
    · simp [Finset.sum_range_succ, hF0]
    · field_simp
      norm_num
    · rw [one_div_div, div_pow]
      field_simp
      ring

end Compression

/-- A low band of a low band is a low band of the large Hamiltonian. The isometries need not
compose, since the low band of the compressed Hamiltonian is only close to the given one.
`module: band-composition.main` -/
theorem IsBandApproximation.trans {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [CompleteSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] [CompleteSpace Y] {h : E →L[ℂ] E}
    {Λ : Y →L[ℂ] Y} {K : X →L[ℂ] X} {J₁ : Y →L[ℂ] E} {J₂ : X →L[ℂ] Y}
    {p₁ q₁ g₁ p₂ q₂ g₂ v : ℝ} (hh : IsSelfAdjoint h) (hΛ : IsSelfAdjoint Λ)
    (h₁ : IsBandApproximation h Λ J₁ p₁ q₁ g₁) (h₂ : IsBandApproximation Λ K J₂ p₂ q₂ g₂)
    (hJ₂ : ‖J₂‖ ≤ 1) (hv : 0 < v) (hv' : ‖K‖ + q₁ + q₂ ≤ v) (hg₂ : 16 * v ≤ g₂) :
    IsBandApproximation h K (J₁ ∘L J₂) (p₁ + p₂ + 16 * v / g₂) (q₁ + q₂ + 128 * v ^ 2 / g₂)
      (min g₁ (7 * g₂ / 8)) := by
  obtain ⟨B₁, hr₁, hp₁, hq₁, hgap₁⟩ := h₁
  obtain ⟨B₂, hr₂, hp₂, hq₂, hgap₂⟩ := h₂
  obtain ⟨F, hFK, hF⟩ := of_norm_sub_le hΛ (isSelfAdjoint_compression hh _) hq₁ hr₂ hq₂ hgap₂
    hv hv' hg₂
  obtain ⟨B, hr, hp, hq, hgap⟩ := of_compression hh hr₁ hgap₁ hF
  refine ⟨B, hr, ?_, ?_, hgap⟩
  · have h3 : ‖B₁.toContinuousLinearMap ∘L (B₂.toContinuousLinearMap - J₂)‖ ≤ p₂ := by
      refine (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right
        B₁.norm_toContinuousLinearMap_le (norm_nonneg _)).trans ?_)
      rwa [one_mul]
    have h4 : ‖(B₁.toContinuousLinearMap - J₁) ∘L J₂‖ ≤ p₁ := by
      refine (opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left hJ₂ (norm_nonneg _)).trans ?_)
      rwa [mul_one]
    have h5 : B.toContinuousLinearMap - J₁ ∘L J₂ =
        (B.toContinuousLinearMap - B₁.toContinuousLinearMap ∘L B₂.toContinuousLinearMap) +
          B₁.toContinuousLinearMap ∘L (B₂.toContinuousLinearMap - J₂) +
          (B₁.toContinuousLinearMap - J₁) ∘L J₂ := by
      rw [comp_sub, sub_comp]
      abel
    rw [h5]
    linarith [norm_add₃_le (a := B.toContinuousLinearMap -
      B₁.toContinuousLinearMap ∘L B₂.toContinuousLinearMap)
      (b := B₁.toContinuousLinearMap ∘L (B₂.toContinuousLinearMap - J₂))
      (c := (B₁.toContinuousLinearMap - J₁) ∘L J₂)]
  · linarith [norm_sub_le_norm_sub_add_norm_sub
      (adjoint B.toContinuousLinearMap ∘L h ∘L B.toContinuousLinearMap) F K]

end CftAnyons
