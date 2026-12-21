/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.CoherentIdle
public import CftAnyons.Results.Carrier.HoppingCompression
public import CftAnyons.Results.Carrier.ProgramCompression
public import CftAnyons.Results.Carrier.SelectorAssembly.FirstStage
public import CftAnyons.Results.Carrier.SelectorAssembly.SecondStage
public import CftAnyons.Results.Carrier.SelectorAssembly.Sector
public import CftAnyons.Results.Carrier.SelectorPath
public import CftAnyons.Results.Carrier.TwoStageHeat

/-!
# The two stages of the selector assembly on the one-mark sector

On the one-mark sector `V` the compression of `𝖪 = A₁ C + A₂ (G - b) + B` splits as
`C₁ + G₁ + B₁`. The kernel isometry `U₁` of the clock and the coherent isometry `U₂` satisfy the
hypotheses of `module: two-stage-heat`, the compression of `B₁` to the range of `U₁ U₂` is
`J† K₀ J`, and the coherent idle embedding `D₁` lies within `√(2 (1 - Z^{-1/2}))` of `U₁ U₂`.

This is a part of `module: selector-assembly`, steps ⟨1⟩5 to ⟨1⟩9.
-/

@[expose] public section

open ContinuousLinearMap NormedSpace Module
open scoped InnerProduct InnerProductSpace TensorProduct

namespace CftAnyons.Selector

section Coherent

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
  [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
  [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
  [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
  {δ : ℝ} {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e}
  {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
  [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
  [∀ q, InnerProductSpace ℂ (M₀ q)] [∀ q, FiniteDimensional ℂ (M₀ q)]
  [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ (G₀ q)]
  [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S]
  {i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q} {j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q} {m : ℕ} {hm : m ≤ n - 1}
  {Y : Fin m → Submodule ℂ S}
  (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
  {z : Q} {f₀ : F₀ z} {g₀ : G₀ z} (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ z g₀ = i₀ z f₀)
  {V : Submodule ℂ (PiLp 2 F)} {U₁ : PiLp 2 (fun _ : Fin n ↦ ↥(⨅ k, Y k)) →ₗᵢ[ℂ] ↥V}
  (hU₁ : ∀ x, (U₁ x : PiLp 2 F) = ∑ j, (c z).kernelVec f₀ g₀ j (x j))
  {p : ℂ} {U₂ : ↥(⨅ k, Y k) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n ↦ ↥(⨅ k, Y k))}
  (hU₂ : ∀ v, U₂ v =
    WithLp.toLp 2 fun j : Fin n ↦ ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ (j : ℕ)) • v)

include hf₀ hg₀ hU₁ in
/-- The matrix elements of the hopping compressed to the kernel isometry. -/
theorem inner_single_compression_markHopping (hn : 2 ≤ n) (ph : Q → ℂ)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (θ : ℂ) (hθ : ‖θ‖ = 1)
    (hhop : ∀ (e : HopEdge Q n) (j : Fin n), e.src = clockPathWord z j .idle → ∀ v : ↥(⨅ k, Y k),
      (blockOp e.src e.tgt (h e)
        (PiLp.single 2 (clockPathWord z j .idle) ((c z).idle j |>.symm (f₀ ⊗ₜ (v : S)))))
          (clockPathWord z (finRotate n j) .idle) =
        ((c z).idle (finRotate n j)).symm ((if (j : ℕ) + 1 = n then θ else 1) • (f₀ ⊗ₜ (v : S))))
    (A₂ b : ℝ) (j j' : Fin n) (v v' : ↥(⨅ k, Y k)) :
    haveI : NeZero n := ⟨by omega⟩
    ⟪PiLp.single 2 j' v', (U₁.toContinuousLinearMap† ∘L
        (V.subtypeL† ∘L (A₂ • (markHopping ph h - b • 1)) ∘L V.subtypeL) ∘L
        U₁.toContinuousLinearMap) (PiLp.single 2 j v)⟫_ℂ =
      (A₂ : ℂ) * ((if j = j' then 2 else 0 : ℂ) -
        (((1 + ((n : ℝ) + m) * δ ^ 2)⁻¹ : ℝ) : ℂ) *
          (ph z * twistedShift n θ j' j + star (ph z * twistedShift n θ j j')) -
        (b : ℂ) * (if j = j' then 1 else 0)) * ⟪v', v⟫_ℂ := by
  have hsingle := kernelIsometry_single (c z) f₀ g₀ hf₀ hg₀ V U₁ hU₁
  have hhopc := inner_kernelVec_markHopping δ α β hn i₀ j₀ m hm Y c z f₀ g₀ hf₀ hg₀ ph h θ hθ hhop
  simp only [comp_apply, adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    Submodule.subtypeL_apply]
  rw [hsingle, hsingle, inner_real_smul_apply, sub_apply, inner_sub_right, inner_real_smul_apply,
    one_apply_eq_self, hhopc, (c z).inner_kernelVec f₀ g₀ hf₀ hg₀, ← Submodule.coe_inner]
  split_ifs <;> ring

include hf₀ hg₀ hU₁ hU₂

omit [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)] [∀ e, FiniteDimensional ℂ (M e)]
  [∀ e, CompleteSpace (M e)] [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, FiniteDimensional ℂ (M₀ q)]
  [∀ q, FiniteDimensional ℂ (G₀ q)] [FiniteDimensional ℂ S] in
/-- The kernel isometry after the coherent isometry is the coherent kernel state
`Ξ v = n^{-1/2} ∑_j p^j η_j ⊗ v`. -/
theorem coe_kernelIsometry_coherentIsometry (v : ↥(⨅ k, Y k)) :
    ((U₁ (U₂ v) : ↥V) : PiLp 2 F) =
      ∑ j : Fin n, ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ (j : ℕ)) •
        (c z).kernelVec f₀ g₀ j v := by
  have hsingle := kernelIsometry_single (c z) f₀ g₀ hf₀ hg₀ V U₁ hU₁
  have hkv_smul (j : Fin n) (a : ℂ) (v : ↥(⨅ k, Y k)) :
      (c z).kernelVec f₀ g₀ j (a • v) = a • (c z).kernelVec f₀ g₀ j v := by
    rw [← hsingle, ← hsingle, PiLp.single_smul, map_smul, Submodule.coe_smul]
  rw [hU₁, hU₂]
  simp only [hkv_smul]

/-- The coherent idle embedding, as a map into the one-mark sector, is a contraction within
`√(2 (1 - Z^{-1/2}))` of the coherent kernel state. -/
theorem exists_idleEmbedding_codRestrict [NeZero n] (hp : ‖p‖ = 1)
    (hV : ∀ x, x ∈ V ↔ ∀ w, x w ≠ 0 → markCount w = 1) :
    ∃ D₁ : ↥(⨅ k, Y k) →L[ℂ] ↥V, ‖D₁‖ ≤ 1 ∧
      ‖D₁ - U₁.toContinuousLinearMap ∘L U₂.toContinuousLinearMap‖ ≤
        Real.sqrt (2 * (1 - (1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)))) ∧
      V.subtypeL ∘L D₁ = (c z).idleEmbedding f₀ p := by
  have hmemD (v : ↥(⨅ k, Y k)) : (c z).idleEmbedding f₀ p v ∈ V := by
    rw [hV]
    intro w hw
    by_contra hne
    exact hw ((c z).idleEmbedding_apply_of_forall_ne f₀ p v fun j hj ↦
      hne (by rw [hj]; exact markCount_clockPathWord _ _ _))
  let D₁ := ((c z).idleEmbedding f₀ p).codRestrict V hmemD
  have hDv (v : ↥(⨅ k, Y k)) : ((D₁ v : ↥V) : PiLp 2 F) = (c z).idleEmbedding f₀ p v := rfl
  refine ⟨D₁, opNorm_le_bound _ zero_le_one fun v ↦ ?_,
    opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_, by ext v : 1; rfl⟩
  · rw [one_mul, ← Submodule.norm_coe, hDv, (c z).norm_idleEmbedding f₀ hf₀ hp (NeZero.ne n)]
  · have hd := (norm_idleEmbedding_sub δ α β i₀ j₀ m hm Y c z f₀ g₀ hf₀ hg₀ p hp
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) v).2.2
    rw [← Submodule.norm_coe, sub_apply, Submodule.coe_sub, hDv, comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
      coe_kernelIsometry_coherentIsometry c hf₀ hg₀ hU₁ hU₂, ← Real.sqrt_sq (norm_nonneg _), hd,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The program compressed to the coherent kernel states is `J† K₀ J`. -/
theorem compression_blockDiag_coherent (hp : ‖p‖ = 1) (κ : ∀ w, F w →L[ℂ] F w)
    (Kpos : Fin n → S →L[ℂ] S)
    (hκ : ∀ j v v', ⟪(c z).kernelVec f₀ g₀ j v', blockDiag κ ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
      ⟪(v' : S), Kpos j v⟫_ℂ) :
    (U₁.toContinuousLinearMap ∘L U₂.toContinuousLinearMap)† ∘L
        (V.subtypeL† ∘L blockDiag κ ∘L V.subtypeL) ∘L
        (U₁.toContinuousLinearMap ∘L U₂.toContinuousLinearMap) =
      (⨅ k, Y k).subtypeL† ∘L ((n : ℂ)⁻¹ • ∑ j, (⨅ k, Y k).subtypeL ∘L (⨅ k, Y k).subtypeL† ∘L
        Kpos j ∘L (⨅ k, Y k).subtypeL ∘L (⨅ k, Y k).subtypeL†) ∘L (⨅ k, Y k).subtypeL := by
  set J := (⨅ k, Y k).subtypeL
  have hJJ : J† ∘L J = 1 := by
    ext x : 1
    simp [J, Submodule.adjoint_subtypeL]
  have hJleft (v : ↥(⨅ k, Y k)) : (J†) (J v) = v := DFunLike.congr_fun hJJ v
  have hJJy (v : ↥(⨅ k, Y k)) (y : S) : ⟪J v, J ((J†) y)⟫_ℂ = ⟪J v, y⟫_ℂ := by
    rw [← adjoint_inner_left, hJleft, adjoint_inner_right]
  have hcoh := coherent_compression δ α β i₀ j₀ m hm Y c z f₀ g₀ κ Kpos hκ p hp
  ext v : 1
  apply ext_inner_left ℂ
  intro v'
  have h1 := hcoh v v'
  simp only [comp_apply, adjoint_inner_right, Submodule.subtypeL_apply,
    LinearIsometry.coe_toContinuousLinearMap, coe_kernelIsometry_coherentIsometry c hf₀ hg₀ hU₁ hU₂]
  rw [h1]
  simp only [smul_apply, inner_smul_right, sum_apply, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [comp_apply, hJleft, hJJy]
  rfl

end Coherent

/-- On the one-mark sector, the kernel isometry `U₁`, the coherent isometry `U₂` and the coherent
idle embedding `D₁` satisfy the hypotheses of `module: two-stage-heat`, and the compression of the
program to the range of `U₁ U₂` is `J† K₀ J`. -/
theorem exists_oneMark_stages
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
    [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
    [∀ q, InnerProductSpace ℂ (M₀ q)] [∀ q, FiniteDimensional ℂ (M₀ q)]
    [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ (G₀ q)]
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
    (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (V : Submodule ℂ (PiLp 2 F))
    (hV : ∀ x, x ∈ V ↔ ∀ w, x w ≠ 0 → markCount w = 1) :
    let Z := 1 + ((n : ℝ) + m) * δ ^ 2
    let b := 2 * (1 - Z⁻¹)
    let Λ := min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + m) ^ 2))
    let B := blockDiag κ
    let L := V.subtypeL
    let C₁ := L† ∘L (A₁ • clockSelector δ α β) ∘L L
    let G₁ := L† ∘L (A₂ • (markHopping p h - b • 1)) ∘L L
    let B₁ := L† ∘L B ∘L L
    let J := (⨅ k, Y k).subtypeL
    let K₀ : S →L[ℂ] S := (n : ℂ)⁻¹ • ∑ j, J ∘L J† ∘L Kpos j ∘L J ∘L J†
    let β₁ := 4 * A₂ + ‖B‖
    let Γ := A₁ * Λ
    let γ := 16 * A₂ / (Z * n ^ 2)
    4 * β₁ < Γ →
    ∃ (U₁ : PiLp 2 (fun _ : Fin n ↦ ↥(⨅ k, Y k)) →L[ℂ] ↥V)
      (U₂ : ↥(⨅ k, Y k) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ ↥(⨅ k, Y k)))
      (D₁ : ↥(⨅ k, Y k) →L[ℂ] ↥V),
      U₂† ∘L U₂ = 1 ∧ LowBand U₁ C₁ (G₁ + B₁) β₁ Γ ∧ (U₁† ∘L G₁ ∘L U₁) ∘L (U₂ ∘L U₂†) = 0 ∧
      γ • (1 - U₂ ∘L U₂†) ≤ U₁† ∘L G₁ ∘L U₁ ∧
      (U₁ ∘L U₂)† ∘L B₁ ∘L (U₁ ∘L U₂) = J† ∘L K₀ ∘L J ∧ ‖D₁‖ ≤ 1 ∧
      ‖D₁ - U₁ ∘L U₂‖ ≤ Real.sqrt (2 * (1 - Z ^ (-(1 / 2 : ℝ)))) ∧
      L ∘L D₁ = (c z).idleEmbedding f₀ (p z) ∧ finrank ℂ ↥(⨅ k, Y k) ≤ finrank ℂ ↥V := by
  intro Z b Λ B L C₁ G₁ B₁ J K₀ β₁ Γ γ h4₁
  have : NeZero n := ⟨by omega⟩
  have hZ : 1 ≤ Z := by
    have : 0 ≤ ((n : ℝ) + m) * δ ^ 2 := by positivity
    simp only [Z]
    linarith
  have hZpos : 0 < Z := by linarith
  have hb₀ : 0 ≤ b := by
    have := inv_le_one_of_one_le₀ hZ
    simp only [b]
    linarith
  have hb₂ : b ≤ 2 := by
    have := inv_nonneg.mpr hZpos.le
    simp only [b]
    linarith
  obtain ⟨-, hker, hgap⟩ :=
    kernel_and_gap δ α β hn hδ hδ' i₀ j₀ m hm Y c σ hσ hi z f₀ g₀ hf₀ hg₀ hz hq
  obtain ⟨U₁, hU₁⟩ := exists_kernelIsometry (c z) f₀ g₀ hf₀ hg₀ V hV
  have hCsa : IsSelfAdjoint (clockSelector δ α β) :=
    (nonneg_iff_isPositive.mp (clockSelector_nonneg δ α β)).isSelfAdjoint
  have hker' : ∀ x : PiLp 2 F, (∀ w, x w ≠ 0 → markCount w = 1) →
      (∃ v : Fin n → ↥(⨅ k, Y k), x = ∑ j, (c z).kernelVec f₀ g₀ j (v j)) →
        clockSelector δ α β x = 0 := fun x hx hv ↦ (hker x hx).mpr hv
  obtain ⟨hGB, hGBn⟩ :=
    isSelfAdjoint_and_norm_compression_le p hp h hh V hV b hb₀ hb₂ A₂ hA₂.le κ hκsa
  have hl := lowBand_kernelIsometry (c z) f₀ g₀ hf₀ hg₀ V hV U₁ hU₁ (clockSelector δ α β) hCsa
      hker' Λ hgap A₁ hA₁.le (G₁ + B₁) hGB β₁ hGBn h4₁
  -- the second stage
  have hθ : ‖θ‖ = 1 := by
    have h2 := congrArg norm hpθ
    rwa [norm_mul, norm_pow, hp z, one_pow, one_mul, norm_one] at h2
  obtain ⟨U₂, hU₂⟩ := exists_coherentIsometry (X := ↥(⨅ k, Y k)) (NeZero.ne n) (hp z)
  have hM := inner_single_compression_markHopping c hf₀ hg₀ hU₁ hn p h θ hθ hhop A₂ b
  obtain ⟨hG₀, hG₁⟩ := coherent_second_stage (hp z) hpθ hZ hA₂.le U₂ hU₂ _ hM
  have hU₂U₂ : U₂.toContinuousLinearMap† ∘L U₂.toContinuousLinearMap = 1 :=
    (norm_map_iff_adjoint_comp_self U₂.toContinuousLinearMap).mp fun x ↦ U₂.norm_map x
  obtain ⟨D₁, hD₁n, hζ, hLD⟩ :=
    exists_idleEmbedding_codRestrict c hf₀ hg₀ hU₁ hU₂ (hp z) hV
  have hKX := compression_blockDiag_coherent c hf₀ hg₀ hU₁ hU₂ (hp z) κ Kpos hκ
  have hfin : finrank ℂ ↥(⨅ k, Y k) ≤ finrank ℂ ↥V :=
    LinearMap.finrank_le_finrank_of_injective (f := (U₁.comp U₂).toLinearMap)
      (U₁.comp U₂).injective
  exact ⟨U₁.toContinuousLinearMap, U₂.toContinuousLinearMap, D₁, hU₂U₂, hl, hG₀, hG₁, hKX, hD₁n,
    hζ, hLD, hfin⟩

end CftAnyons.Selector
