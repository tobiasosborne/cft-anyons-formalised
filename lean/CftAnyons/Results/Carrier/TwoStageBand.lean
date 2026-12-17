/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.LowBandCompression
public import CftAnyons.Results.Carrier.SpectralGap

/-!
# Two nested low bands

Applying the low-band estimates twice gives an isometric embedding of the second band into the
original space. The compression errors add, and the final orthogonal complement has a quadratic
form bound given by the smaller of the two gap bounds.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace

namespace CftAnyons

open ContinuousLinearMap

variable {K₂ K₁ H : Type*}
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [FiniteDimensional ℂ K₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [FiniteDimensional ℂ K₁]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private theorem isometry_norm_le_one (V : K₁ →L[ℂ] H) (hV : V† ∘L V = 1) : ‖V‖ ≤ 1 :=
  V.opNorm_le_bound zero_le_one fun x ↦ by
    rw [V.norm_map_iff_adjoint_comp_self.2 hV, one_mul]

private theorem norm_compress_le (V : K₁ →L[ℂ] H) (hV : V† ∘L V = 1) (A : H →L[ℂ] H) :
    ‖V† ∘L A ∘L V‖ ≤ ‖A‖ := by
  have h := isometry_norm_le_one V hV
  calc
    ‖V† ∘L A ∘L V‖ ≤ ‖V†‖ * ‖A ∘L V‖ := opNorm_comp_le _ _
    _ ≤ ‖A ∘L V‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg _) h
    _ ≤ ‖A‖ := (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h)

private theorem range_eq_of_comp_adjoint_eq (V : K₁ →L[ℂ] H) (hV : V† ∘L V = 1)
    (E : Submodule ℂ H) (hE : V ∘L V† = E.starProjection) : V.range = E := by
  have hPV : E.starProjection ∘L V = V := by
    rw [← hE, comp_assoc, hV, one_def, comp_id]
  apply le_antisymm
  · rintro _ ⟨k, rfl⟩
    rw [← Submodule.range_starProjection E]
    exact ⟨V k, DFunLike.congr_fun hPV k⟩
  · rw [← Submodule.range_starProjection E, ← hE]
    rintro _ ⟨x, rfl⟩
    exact ⟨(V†) x, rfl⟩

/-- Two successive polar isometries give an invariant band, with additive norm and compression
errors and a lower bound on its orthogonal complement. `module: two-stage-band.band` -/
theorem exists_twoStageBand (U₁ : K₁ →L[ℂ] H) (U₂ : K₂ →L[ℂ] K₁)
    (hU₂ : U₂† ∘L U₂ = 1) (C G B : H →L[ℂ] H) (β b Γ γ : ℝ)
    (hG : IsSelfAdjoint G) (hB : IsSelfAdjoint B) (h₁ : LowBand U₁ C (G + B) β Γ)
    (hG₀ : (U₁† ∘L G ∘L U₁) ∘L (U₂ ∘L U₂†) = 0)
    (hG₁ : γ • (1 - U₂ ∘L U₂†) ≤ U₁† ∘L G ∘L U₁) (hb : ‖B‖ ≤ b)
    (hγ : 4 * (b + 8 * β ^ 2 / Γ) < γ) :
    let β' := b + 8 * β ^ 2 / Γ
    let T := C + (G + B)
    let U := U₁ ∘L U₂
    ∃ W : K₂ →L[ℂ] H, W† ∘L W = 1 ∧ Commute T (W ∘L W†) ∧
      ‖W - U‖ ≤ 4 * β / Γ + 4 * β' / γ ∧
      ‖W† ∘L T ∘L W - U† ∘L B ∘L U‖ ≤ 8 * β ^ 2 / Γ + 8 * β' ^ 2 / γ ∧
      ∀ x ∈ W.rangeᗮ, min (Γ - β) (γ - β') * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  intro β' T U
  have hc₁ : β < Γ - β := by linarith [h₁.nonneg, h₁.four_mul_lt]
  let E₁ := spectralSubspaceLE T β
  let W₁ := polarIsometry U₁ E₁.starProjection
  let X₁ := W₁† ∘L T ∘L W₁
  let G₁ := U₁† ∘L G ∘L U₁
  let R := X₁ - U₁† ∘L (G + B) ∘L U₁
  let B₁ := X₁ - G₁
  obtain ⟨-, hW₁, hQ₁⟩ := h₁.polarIsometry_spec le_rfl hc₁
  change W₁† ∘L W₁ = 1 at hW₁
  change W₁ ∘L W₁† = E₁.starProjection at hQ₁
  have hT : IsSelfAdjoint T := h₁.isSelfAdjoint_left.add (hG.add hB)
  have hX₁ : IsSelfAdjoint X₁ := by simpa [X₁] using hT.conj_adjoint (W₁†)
  have hG₁sa : IsSelfAdjoint G₁ := by simpa [G₁] using hG.conj_adjoint (U₁†)
  have hR : ‖R‖ ≤ 8 * β ^ 2 / Γ := h₁.norm_compression_sub_le le_rfl hc₁
  have hB₁decomp : B₁ = R + U₁† ∘L B ∘L U₁ := by
    simp only [B₁, R, G₁, add_comp, comp_add]
    abel
  have hB₁ : ‖B₁‖ ≤ β' := by
    rw [hB₁decomp]
    calc
      _ ≤ ‖R‖ + ‖U₁† ∘L B ∘L U₁‖ := norm_add_le _ _
      _ ≤ 8 * β ^ 2 / Γ + b :=
        add_le_add hR ((norm_compress_le U₁ h₁.adjoint_comp_self B).trans hb)
      _ = β' := add_comm _ _
  have h₂ : LowBand U₂ G₁ B₁ β' γ := ⟨hU₂, hG₀, hG₁, hX₁.sub hG₁sa, hB₁, hγ⟩
  have hc₂ : β' < γ - β' := by linarith [h₂.nonneg, h₂.four_mul_lt]
  have hsum : G₁ + B₁ = X₁ := by simp [B₁]
  let E₂ := spectralSubspaceLE X₁ β'
  let W₂ := polarIsometry U₂ E₂.starProjection
  have hspec₂ := h₂.polarIsometry_spec le_rfl hc₂
  dsimp only at hspec₂
  rw [hsum] at hspec₂
  obtain ⟨-, hW₂, hQ₂⟩ := hspec₂
  change W₂† ∘L W₂ = 1 at hW₂
  change W₂ ∘L W₂† = E₂.starProjection at hQ₂
  have hTW₁ : T ∘L W₁ = W₁ ∘L X₁ := by
    have hcomm := commute_starProjection_spectralSubspaceLE T hT β
    change T ∘L E₁.starProjection = E₁.starProjection ∘L T at hcomm
    rw [← hQ₁] at hcomm
    calc
      T ∘L W₁ = T ∘L (W₁ ∘L W₁†) ∘L W₁ := by
        rw [comp_assoc W₁, hW₁, one_def, comp_id]
      _ = W₁ ∘L X₁ := by rw [← comp_assoc T, hcomm]; simp only [X₁, comp_assoc]
  have hW₁T : W₁† ∘L T = X₁ ∘L W₁† := by
    simpa only [adjoint_comp, adjoint_adjoint, hT.adjoint_eq, hX₁.adjoint_eq] using
      congrArg ContinuousLinearMap.adjoint hTW₁
  let W := W₁ ∘L W₂
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show W = W₁ ∘L W₂ from rfl, adjoint_comp, comp_assoc, ← comp_assoc (W₁†),
      hW₁, one_def, id_comp, hW₂]
  · have hcomm := commute_starProjection_spectralSubspaceLE X₁ hX₁ β'
    change X₁ ∘L E₂.starProjection = E₂.starProjection ∘L X₁ at hcomm
    change T ∘L (W ∘L W†) = (W ∘L W†) ∘L T
    have hWW : W ∘L W† = W₁ ∘L E₂.starProjection ∘L W₁† := by
      simp only [W, adjoint_comp, ← hQ₂, comp_assoc]
    rw [hWW, ← comp_assoc T, hTW₁]
    simp only [comp_assoc]
    rw [← comp_assoc X₁, hcomm, comp_assoc, hW₁T]
  · have hclose₁ : ‖W₁ - U₁‖ ≤ 4 * β / Γ := h₁.norm_polarIsometry_sub_le le_rfl hc₁
    have hclose₂ := h₂.norm_polarIsometry_sub_le le_rfl hc₂
    rw [hsum] at hclose₂
    change ‖W₂ - U₂‖ ≤ 4 * β' / γ at hclose₂
    have hdiff : W - U = (W₁ - U₁) ∘L W₂ + U₁ ∘L (W₂ - U₂) := by
      simp only [W, U, sub_comp, comp_sub]
      abel
    rw [hdiff]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (isometry_norm_le_one W₂ hW₂)).trans hclose₁)
    · exact (opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _)
          (isometry_norm_le_one U₁ h₁.adjoint_comp_self)).trans hclose₂)
  · have hcompress₂ := h₂.norm_compression_sub_le le_rfl hc₂
    dsimp only at hcompress₂
    rw [hsum] at hcompress₂
    change ‖W₂† ∘L X₁ ∘L W₂ - U₂† ∘L B₁ ∘L U₂‖ ≤ 8 * β' ^ 2 / γ at hcompress₂
    have hdiff : W† ∘L T ∘L W - U† ∘L B ∘L U =
        (W₂† ∘L X₁ ∘L W₂ - U₂† ∘L B₁ ∘L U₂) + U₂† ∘L R ∘L U₂ := by
      simp only [W, U, X₁, adjoint_comp, hB₁decomp, add_comp, comp_add, comp_assoc]
      abel
    rw [hdiff, add_comm (8 * β ^ 2 / Γ)]
    exact (norm_add_le _ _).trans (add_le_add hcompress₂ ((norm_compress_le U₂ hU₂ R).trans hR))
  · intro x hx
    let k := (W₁†) x
    let y := x - W₁ k
    have hsplit : x = y + W₁ k := by simp [y]
    have hWy : (W₁†) y = 0 := by
      rw [show y = x - W₁ k from rfl, map_sub,
        show (W₁†) (W₁ k) = k from DFunLike.congr_fun hW₁ k]
      exact sub_self _
    have hy : y ∈ E₁ᗮ := by
      rw [← range_eq_of_comp_adjoint_eq W₁ hW₁ E₁ hQ₁, orthogonal_range]
      exact hWy
    have hk : k ∈ E₂ᗮ := by
      rw [← range_eq_of_comp_adjoint_eq W₂ hW₂ E₂ hQ₂, orthogonal_range]
      rw [orthogonal_range] at hx
      change (W†) x = 0 at hx
      change (W₂†) k = 0
      simpa only [W, adjoint_comp, comp_apply] using hx
    have hintertwine (v : K₁) : T (W₁ v) = W₁ (X₁ v) := DFunLike.congr_fun hTW₁ v
    have hcross (v : K₁) : ⟪y, W₁ v⟫_ℂ = 0 := by rw [← adjoint_inner_left, hWy, inner_zero_left]
    have hcross' : ⟪W₁ k, T y⟫_ℂ = 0 := by
      rw [← adjoint_inner_left T, hT.adjoint_eq, hintertwine, ← inner_conj_symm, hcross, map_zero]
    have hnorm : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖k‖ ^ 2 := by
      calc
        ‖x‖ ^ 2 = ‖y + W₁ k‖ ^ 2 := congrArg (fun z : H ↦ ‖z‖ ^ 2) hsplit
        _ = _ := by
          rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hcross k),
            W₁.norm_map_iff_adjoint_comp_self.2 hW₁, ← pow_two, ← pow_two]
    have hform : ⟪x, T x⟫_ℂ = ⟪y, T y⟫_ℂ + ⟪k, X₁ k⟫_ℂ := by
      have hdiag : ⟪W₁ k, T (W₁ k)⟫_ℂ = ⟪k, X₁ k⟫_ℂ := by
        rw [← adjoint_inner_right W₁]
        rfl
      calc
        ⟪x, T x⟫_ℂ = ⟪y + W₁ k, T (y + W₁ k)⟫_ℂ :=
          congrArg (fun z : H ↦ ⟪z, T z⟫_ℂ) hsplit
        _ = _ := by simp only [map_add, inner_add_left, inner_add_right, hcross', hdiag,
          show ⟪y, T (W₁ k)⟫_ℂ = 0 by rw [hintertwine, hcross], zero_add, add_zero]
    have hhigh₁ : (Γ - β) * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, T y⟫_ℂ := h₁.le_re_inner le_rfl hc₁ y hy
    have hhigh₂ := h₂.le_re_inner le_rfl hc₂
    rw [hsum] at hhigh₂
    rw [hnorm, mul_add, hform, map_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hhigh₁)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hhigh₂ k hk))

end CftAnyons
