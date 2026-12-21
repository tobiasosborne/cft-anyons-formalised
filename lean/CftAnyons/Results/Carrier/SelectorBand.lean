/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SelectorAssembly
public import CftAnyons.Results.Carrier.TwoStageBand

/-! # The low band of the selector assembly -/

@[expose] public section

open ContinuousLinearMap Module
open scoped InnerProduct InnerProductSpace TensorProduct

namespace CftAnyons.Selector

private theorem lift_reducingBand {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    (V : Submodule ℂ H) (T : H →L[ℂ] H) (W' : X →L[ℂ] ↥V)
    (hLL : V.subtypeL† ∘L V.subtypeL = 1)
    (hP : V.subtypeL ∘L V.subtypeL† = V.starProjection)
    (hc : Commute T (V.subtypeL ∘L V.subtypeL†)) (hW' : W'† ∘L W' = 1)
    (hc' : Commute (V.subtypeL† ∘L T ∘L V.subtypeL) (W' ∘L W'†))
    {g μ : ℝ} (hgap : ∀ y ∈ W'.rangeᗮ,
      g * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, (V.subtypeL† ∘L T ∘L V.subtypeL) y⟫_ℂ)
    (hoff : ∀ u ∈ Vᗮ, μ * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, T u⟫_ℂ) :
    let W := V.subtypeL ∘L W'
    W† ∘L W = 1 ∧ Commute T (W ∘L W†) ∧
      ∀ x ∈ W.rangeᗮ, min g μ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  let L := V.subtypeL
  change L† ∘L L = 1 at hLL
  change L ∘L L† = V.starProjection at hP
  have hleft (y : ↥V) : (L†) (L y) = y := DFunLike.congr_fun hLL y
  have hcomm (x : H) : T (L ((L†) x)) = L ((L†) (T x)) := DFunLike.congr_fun hc.eq x
  have hTL (y : ↥V) : T (L y) = L ((L†) (T (L y))) := by simpa only [hleft] using hcomm (L y)
  have hLT (x : H) : (L†) (T x) = (L†) (T (L ((L†) x))) := by
    rw [hcomm, hleft]
  intro W
  change (L ∘L W')† ∘L (L ∘L W') = 1 ∧ Commute T ((L ∘L W') ∘L (L ∘L W')†) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · ext y : 1
    simp only [adjoint_comp, comp_apply, hleft, ← comp_apply (W'†) W', hW']
  · ext x : 1
    simp only [adjoint_comp]
    have h := DFunLike.congr_fun hc'.eq ((L†) x)
    change (L†) (T (L (W' ((W'†) ((L†) x))))) =
      W' ((W'†) ((L†) (T (L ((L†) x))))) at h
    calc T (L (W' ((W'†) ((L†) x)))) = L ((L†) (T (L (W' ((W'†) ((L†) x)))))) := hTL _
      _ = L (W' ((W'†) ((L†) (T (L ((L†) x)))))) := congrArg L h
      _ = L (W' ((W'†) ((L†) (T x)))) := by rw [← hLT]
  · intro x hx
    let y := (L†) x
    let u := Vᗮ.starProjection x
    have hu : u ∈ Vᗮ := Vᗮ.starProjection_apply_mem x
    have hy : y ∈ W'.rangeᗮ := by
      rw [orthogonal_range, LinearMap.mem_ker]
      rw [orthogonal_range, LinearMap.mem_ker] at hx
      change ((L ∘L W')†) x = 0 at hx
      change (W'†) ((L†) x) = 0
      rw [adjoint_comp, comp_apply] at hx
      exact hx
    have hLy : L y = V.starProjection x := DFunLike.congr_fun hP x
    have hxu : L y + u = x := by rw [hLy]; exact V.starProjection_add_starProjection_orthogonal x
    have hnorm : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖u‖ ^ 2 := by
      rw [← L.norm_map_iff_adjoint_comp_self.mpr hLL y, hLy]
      exact V.norm_sq_eq_add_norm_sq_starProjection x
    have hTy : T (L y) ∈ V := by
      rw [hTL]
      exact Submodule.coe_mem _
    have hTu : T u ∈ Vᗮ := by
      apply (Submodule.starProjection_apply_eq_zero_iff V).mp
      have hh := DFunLike.congr_fun hc.eq u
      change T ((L ∘L L†) u) = (L ∘L L†) (T u) at hh
      rw [hP, (Submodule.starProjection_apply_eq_zero_iff V).mpr hu, map_zero] at hh
      exact hh.symm
    have hcross : ⟪L y, T u⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.coe_mem y) hTu
    have hform : ⟪x, T x⟫_ℂ = ⟪y, (L† ∘L T ∘L L) y⟫_ℂ + ⟪u, T u⟫_ℂ := by
      rw [← hxu, map_add, inner_add_left, inner_add_right, inner_add_right, hcross,
        Submodule.inner_left_of_mem_orthogonal hTy hu, add_zero, zero_add]
      rw [comp_apply, comp_apply, adjoint_inner_right]
    rw [hnorm, hform, map_add, mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hgap y hy))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hoff u hu))


private theorem norm_lift_sub_le {H X : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup X] [NormedSpace ℂ X]
    (V : Submodule ℂ H) (W D U : X →L[ℂ] ↥V) :
    ‖V.subtypeL ∘L W - V.subtypeL ∘L D‖ ≤ ‖W - U‖ + ‖D - U‖ := by
  rw [← comp_sub]
  calc
    _ ≤ ‖V.subtypeL‖ * ‖W - D‖ := opNorm_comp_le _ _
    _ ≤ ‖W - D‖ := mul_le_of_le_one_left (norm_nonneg _) V.norm_subtypeL_le
    _ ≤ ‖W - U‖ + ‖U - D‖ := norm_sub_le_norm_sub_add_norm_sub W U D
    _ = _ := by rw [norm_sub_rev U D]

/-- The reducing low band of the selector, with distance, compression and complementary gap bounds.
`module: selector-band.band` -/
theorem exists_band
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
    [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
    [∀ q, InnerProductSpace ℂ (M₀ q)]
    [∀ q, FiniteDimensional ℂ (M₀ q)] [∀ q, NormedAddCommGroup (G₀ q)]
    [∀ q, InnerProductSpace ℂ (G₀ q)]
    [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    (hn : 2 ≤ n) (hδ : 0 < δ) (hδ' : δ ≤ 1) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q)
    (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
    (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
    (σ : ℝ) (hσ : 0 < σ)
    (hi : ∀ q f g, ∃ f' g', i₀ q f' = j₀ q g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2)
    (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ z g₀ = i₀ z f₀)
    (hz : ∀ f g, i₀ z f = j₀ z g → ∃ a : ℂ, f = a • f₀)
    (hq : ∀ q, q ≠ z → ∀ f g, i₀ q f = j₀ q g → f = 0)
    (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (hh : ∀ e, ‖h e‖ ≤ 1)
    (θ : ℂ) (hpθ : p z ^ n * θ = 1)
    (hhop : ∀ (e : HopEdge Q n) (j : Fin n), e.src = clockPathWord z j .idle → ∀ v : ↥(⨅ k, Y k),
      (blockOp e.src e.tgt (h e)
        (PiLp.single 2 (clockPathWord z j .idle) ((c z).idle j |>.symm (f₀ ⊗ₜ (v : S)))))
          (clockPathWord z (finRotate n j) .idle) =
        ((c z).idle (finRotate n j)).symm ((if (j : ℕ) + 1 = n then θ else 1) • (f₀ ⊗ₜ (v : S))))
    (κ : ∀ w, F w →L[ℂ] F w) (hκsa : ∀ w, IsSelfAdjoint (κ w)) (Kpos : Fin n → S →L[ℂ] S)
    (hκ : ∀ j v v', ⟪(c z).kernelVec f₀ g₀ j v', blockDiag κ ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
      ⟪(v' : S), Kpos j v⟫_ℂ)
    (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    let Z := 1 + ((n : ℝ) + m) * δ ^ 2
    let b := 2 * (1 - Z⁻¹)
    let Λ := min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + m) ^ 2))
    let B := blockDiag κ
    let Ksel := A₁ • clockSelector δ α β + A₂ • (markHopping p h - b • 1) + B
    let J := (⨅ k, Y k).subtypeL
    let K₀ : S →L[ℂ] S := (n : ℂ)⁻¹ • ∑ j, J ∘L ContinuousLinearMap.adjoint J ∘L Kpos j ∘L J ∘L
      ContinuousLinearMap.adjoint J
    let β₁ := 4 * A₂ + ‖B‖
    let Γ := A₁ * Λ
    let γ := 16 * A₂ / (Z * n ^ 2)
    let β₂ := ‖B‖ + 8 * β₁ ^ 2 / Γ
    let μ := A₂ * (((n : ℝ) ^ 2)⁻¹ - b) - ‖B‖
    4 * β₁ < Γ → 4 * β₂ < γ →
    ∃ W : ↥(⨅ k, Y k) →L[ℂ] PiLp 2 F, ContinuousLinearMap.adjoint W ∘L W = 1 ∧
      Commute Ksel (W ∘L ContinuousLinearMap.adjoint W) ∧
      ‖W - (c z).idleEmbedding f₀ (p z)‖ ≤
        4 * β₁ / Γ + 4 * β₂ / γ + Real.sqrt (2 * (1 - Z ^ (-(1 / 2 : ℝ)))) ∧
      ‖ContinuousLinearMap.adjoint W ∘L Ksel ∘L W - ContinuousLinearMap.adjoint J ∘L K₀ ∘L J‖ ≤
        8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ ∧
      ∀ x ∈ W.rangeᗮ, min (min (Γ - β₁) (γ - β₂)) μ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Ksel x⟫_ℂ := by
  intro Z b Λ B Ksel J K₀ β₁ Γ γ β₂ μ h4₁ h4₂
  obtain ⟨V, hV⟩ := exists_markSector (F := F) (· = 1)
  obtain ⟨U₁, U₂, D₁, hU₂, hlow, hG₀, hG₁, hKX, -, hζ, hLD, -⟩ :=
    exists_oneMark_stages δ α β hn hδ hδ' i₀ j₀ m hm Y c σ hσ hi z f₀ g₀ hf₀ hg₀ hz hq p hp h hh θ
      hpθ hhop κ hκsa Kpos hκ A₁ A₂ hA₁ hA₂ V hV h4₁
  let L := V.subtypeL
  have hLL : L† ∘L L = 1 := by
    ext x : 1
    simp [L, Submodule.adjoint_subtypeL]
  have hP : L ∘L L† = V.starProjection := by
    rw [Submodule.adjoint_subtypeL]
    rfl
  obtain ⟨hc, hoff⟩ :=
    commute_and_le_off_one δ α β p hp h hh hn κ A₁ A₂ b hA₁.le hA₂.le V hV
  change Commute Ksel V.starProjection at hc
  change ∀ x ∈ Vᗮ, μ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Ksel x⟫_ℂ at hoff
  rw [← hP] at hc
  have hGsa : IsSelfAdjoint (A₂ • (markHopping p h - b • 1)) :=
    isSelfAdjoint_real_smul A₂ ((isSelfAdjoint_markHopping p h).sub
      (isSelfAdjoint_real_smul b (IsSelfAdjoint.one _)))
  obtain ⟨W', hW', hc', hdist, hcomp, hgap⟩ :=
    exists_twoStageBand U₁ U₂ hU₂
      (L† ∘L (A₁ • clockSelector δ α β) ∘L L)
      (L† ∘L (A₂ • (markHopping p h - b • 1)) ∘L L) (L† ∘L B ∘L L) β₁ ‖B‖ Γ γ
      (hGsa.adjoint_conj L) ((isSelfAdjoint_blockDiag hκsa).adjoint_conj L) hlow hG₀ hG₁
      (norm_adjoint_comp_comp_le hLL B) h4₂
  have hsum : L† ∘L Ksel ∘L L = L† ∘L (A₁ • clockSelector δ α β) ∘L L +
      L† ∘L (A₂ • (markHopping p h - b • 1)) ∘L L + L† ∘L B ∘L L := by
    simp only [Ksel, add_comp, comp_add]
  rw [← hsum] at hc' hcomp hgap
  rw [hKX] at hcomp
  obtain ⟨hW, hcomm, hform⟩ := lift_reducingBand V Ksel W' hLL hP hc hW' hc' hgap hoff
  refine ⟨L ∘L W', hW, hcomm, ?_, ?_, hform⟩
  · have hD : L ∘L D₁ = (c z).idleEmbedding f₀ (p z) := hLD
    rw [← hD]
    exact (norm_lift_sub_le V W' D₁ (U₁ ∘L U₂)).trans (add_le_add hdist hζ)
  · simp only [adjoint_comp, comp_assoc]
    simpa only [comp_assoc] using hcomp

end CftAnyons.Selector
