/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SelectorAssembly.Lift
public import CftAnyons.Results.Carrier.SelectorAssembly.Stages

/-!
# The heat and the time evolution of the selector assembly

`module: selector-assembly`. Under K1 to K5 for a simple puncture `z`, the selector assembly
`𝖪 = A₁ C + A₂ (G - b) + B` on the word space compares with the program `K₀` on `⋂_k Y_k` through
the coherent idle embedding `D`: the heat `e^{-t𝖪}` differs from `D e^{-tK₀} D†` in trace norm by
the cost of the excited sectors plus a multiple of the trace of `e^{-tK₀/2}` on `⋂_k Y_k`, and
the time evolution `e^{-it𝖪} D` differs from `D e^{-itK₀}` by at most `2η + |t| ε`.

The proof restricts `𝖪` to the one-mark sector `V`, which reduces it (`module: reducing-sector`),
applies `module: two-stage-heat` there with the stages of
`CftAnyons.Selector.exists_oneMark_stages`, and extends `J† K₀ J` from `⋂_k Y_k` to `S` by zero.

## Main results

* `CftAnyons.Selector.traceNorm_heat_sub_le`: the heat bound, output `heat`.
* `CftAnyons.Selector.norm_evolution_sub_le`: the time evolution bound, output `evolution`.
-/

@[expose] public section

open ContinuousLinearMap NormedSpace Module
open scoped InnerProduct InnerProductSpace TensorProduct

namespace CftAnyons.Selector

/-- The heat of the selector assembly compared with that of the program on `⋂_k Y_k`.
`module: selector-assembly.heat` -/
theorem traceNorm_heat_sub_le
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
    (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (κl : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    let Z := 1 + ((n : ℝ) + m) * δ ^ 2
    let b := 2 * (1 - Z⁻¹)
    let Λ := min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + m) ^ 2))
    let B := blockDiag κ
    let Ksel := A₁ • clockSelector δ α β + A₂ • (markHopping p h - b • 1) + B
    let J := (⨅ k, Y k).subtypeL
    let D := (c z).idleEmbedding f₀ (p z) ∘L ContinuousLinearMap.adjoint J
    let K₀ : S →L[ℂ] S := (n : ℂ)⁻¹ • ∑ j, J ∘L ContinuousLinearMap.adjoint J ∘L Kpos j ∘L J ∘L
      ContinuousLinearMap.adjoint J
    let β₁ := 4 * A₂ + ‖B‖
    let Γ := A₁ * Λ
    let γ := 16 * A₂ / (Z * n ^ 2)
    let β₂ := ‖B‖ + 8 * β₁ ^ 2 / Γ
    let μ := A₂ * (((n : ℝ) ^ 2)⁻¹ - b) - ‖B‖
    let ε := 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ
    let η := 4 * β₁ / Γ + 4 * β₂ / γ + Real.sqrt (2 * (1 - Z ^ (-(1 / 2 : ℝ))))
    4 * β₁ < Γ → 4 * β₂ < γ → -κl • (J ∘L ContinuousLinearMap.adjoint J) ≤ K₀ →
    traceNorm (NormedSpace.exp (-t • Ksel) -
        D ∘L NormedSpace.exp (-t • K₀) ∘L ContinuousLinearMap.adjoint D) ≤
      ((finrank ℂ (PiLp 2 F) : ℝ) - finrank ℂ ↥(⨅ k, Y k)) *
          Real.exp (-t * min (min (Γ - β₁) (γ - β₂)) μ) +
      (t * ε * Real.exp (t * (κl / 2 + ε)) + 2 * η * Real.exp (t * κl / 2)) *
        ((LinearMap.trace ℂ S (NormedSpace.exp (-(t / 2) • K₀) : S →L[ℂ] S)).re -
          ((finrank ℂ S : ℝ) - finrank ℂ ↥(⨅ k, Y k))) := by
  intro Z b Λ B Ksel J D K₀ β₁ Γ γ β₂ μ ε η h4₁ h4₂ hκl
  obtain ⟨V, hV⟩ := exists_markSector (F := F) (· = 1)
  obtain ⟨U₁, U₂, D₁, hU₂, hlow, hG₀, hG₁, hKX, hD₁n, hζ, hLD, hfin⟩ :=
    exists_oneMark_stages δ α β hn hδ hδ' i₀ j₀ m hm Y c σ hσ hi z f₀ g₀ hf₀ hg₀ hz hq p hp h hh θ
      hpθ hhop κ hκsa Kpos hκ A₁ A₂ hA₁ hA₂ V hV h4₁
  set L := V.subtypeL with hLdef
  have hLL : L† ∘L L = 1 := by
    ext x : 1
    simp [L, Submodule.adjoint_subtypeL]
  have hJJ : J† ∘L J = 1 := by
    ext x : 1
    simp [J, Submodule.adjoint_subtypeL]
  have hJleft (v : ↥(⨅ k, Y k)) : (J†) (J v) = v := DFunLike.congr_fun hJJ v
  -- the one-mark sector reduces the selector assembly
  obtain ⟨hcomm, hoff⟩ :=
    commute_and_le_off_one δ α β p hp h hh hn κ A₁ A₂ b hA₁.le hA₂.le V hV
  have hc : Commute Ksel (L ∘L L†) := by
    have hP : L ∘L L† = V.starProjection := by
      rw [Submodule.adjoint_subtypeL]
      rfl
    rw [hP]
    exact hcomm
  have hKsa : IsSelfAdjoint Ksel := isSelfAdjoint_selector δ α β p h κ hκsa A₁ A₂ b
  have hμ : ∀ x ∈ (L : ↥V →ₗ[ℂ] PiLp 2 F).rangeᗮ, μ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Ksel x⟫_ℂ := by
    intro x hx
    change x ∈ (LinearMap.range V.subtype)ᗮ at hx
    rw [Submodule.range_subtype] at hx
    exact hoff x hx
  -- the two stages on the one-mark sector
  have hGsa : IsSelfAdjoint (A₂ • (markHopping p h - b • 1)) := by
    have h1 : IsSelfAdjoint (1 : PiLp 2 F →L[ℂ] PiLp 2 F) := IsSelfAdjoint.one _
    exact isSelfAdjoint_real_smul A₂ ((isSelfAdjoint_markHopping p h).sub
      (isSelfAdjoint_real_smul b h1))
  have hsum : L† ∘L Ksel ∘L L = L† ∘L (A₁ • clockSelector δ α β) ∘L L +
      L† ∘L (A₂ • (markHopping p h - b • 1)) ∘L L + L† ∘L B ∘L L := by
    simp only [Ksel, add_comp, comp_add]
  have hK₀ : J ∘L (J† ∘L K₀ ∘L J) ∘L J† = K₀ := by
    ext y : 1
    simp only [K₀, comp_apply, smul_apply, map_smul, sum_apply, map_sum, hJleft]
  exact traceNorm_heat_sub_le_of_stages L hLL Ksel hKsa hc μ hμ U₁ U₂ hU₂ _ _ _ hsum β₁ ‖B‖ Γ γ
    (hGsa.adjoint_conj L) ((isSelfAdjoint_blockDiag hκsa).adjoint_conj L) hlow hG₀ hG₁
    (norm_adjoint_comp_comp_le hLL B) h4₂ J hJJ K₀ hK₀ hKX κl hκl D₁ hD₁n _ hζ hfin D
    (by simp only [D, ← hLD, comp_assoc]) t ht

/-- The time evolution of the selector assembly compared with that of the program on `⋂_k Y_k`.
`module: selector-assembly.evolution` -/
theorem norm_evolution_sub_le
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
    (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (t : ℝ) :
    let Z := 1 + ((n : ℝ) + m) * δ ^ 2
    let b := 2 * (1 - Z⁻¹)
    let Λ := min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + m) ^ 2))
    let B := blockDiag κ
    let Ksel := A₁ • clockSelector δ α β + A₂ • (markHopping p h - b • 1) + B
    let J := (⨅ k, Y k).subtypeL
    let D := (c z).idleEmbedding f₀ (p z) ∘L ContinuousLinearMap.adjoint J
    let K₀ : S →L[ℂ] S := (n : ℂ)⁻¹ • ∑ j, J ∘L ContinuousLinearMap.adjoint J ∘L Kpos j ∘L J ∘L
      ContinuousLinearMap.adjoint J
    let β₁ := 4 * A₂ + ‖B‖
    let Γ := A₁ * Λ
    let γ := 16 * A₂ / (Z * n ^ 2)
    let β₂ := ‖B‖ + 8 * β₁ ^ 2 / Γ
    let ε := 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ
    let η := 4 * β₁ / Γ + 4 * β₂ / γ + Real.sqrt (2 * (1 - Z ^ (-(1 / 2 : ℝ))))
    4 * β₁ < Γ → 4 * β₂ < γ →
    ‖NormedSpace.exp ((-(t : ℂ) * Complex.I) • Ksel) ∘L D -
        D ∘L NormedSpace.exp ((-(t : ℂ) * Complex.I) • K₀)‖ ≤ 2 * η + |t| * ε := by
  intro Z b Λ B Ksel J D K₀ β₁ Γ γ β₂ ε η h4₁ h4₂
  obtain ⟨V, hV⟩ := exists_markSector (F := F) (· = 1)
  obtain ⟨U₁, U₂, D₁, hU₂, hlow, hG₀, hG₁, hKX, -, hζ, hLD, -⟩ :=
    exists_oneMark_stages δ α β hn hδ hδ' i₀ j₀ m hm Y c σ hσ hi z f₀ g₀ hf₀ hg₀ hz hq p hp h hh θ
      hpθ hhop κ hκsa Kpos hκ A₁ A₂ hA₁ hA₂ V hV h4₁
  set L := V.subtypeL with hLdef
  have hLL : L† ∘L L = 1 := by
    ext x : 1
    simp [L, Submodule.adjoint_subtypeL]
  have hJJ : J† ∘L J = 1 := by
    ext x : 1
    simp [J, Submodule.adjoint_subtypeL]
  have hJleft (v : ↥(⨅ k, Y k)) : (J†) (J v) = v := DFunLike.congr_fun hJJ v
  -- the one-mark sector reduces the selector assembly
  obtain ⟨hcomm, -⟩ :=
    commute_and_le_off_one δ α β p hp h hh hn κ A₁ A₂ b hA₁.le hA₂.le V hV
  have hc : Commute Ksel (L ∘L L†) := by
    have hP : L ∘L L† = V.starProjection := by
      rw [Submodule.adjoint_subtypeL]
      rfl
    rw [hP]
    exact hcomm
  -- the two stages on the one-mark sector
  have hGsa : IsSelfAdjoint (A₂ • (markHopping p h - b • 1)) := by
    have h1 : IsSelfAdjoint (1 : PiLp 2 F →L[ℂ] PiLp 2 F) := IsSelfAdjoint.one _
    exact isSelfAdjoint_real_smul A₂ ((isSelfAdjoint_markHopping p h).sub
      (isSelfAdjoint_real_smul b h1))
  have hsum : L† ∘L Ksel ∘L L = L† ∘L (A₁ • clockSelector δ α β) ∘L L +
      L† ∘L (A₂ • (markHopping p h - b • 1)) ∘L L + L† ∘L B ∘L L := by
    simp only [Ksel, add_comp, comp_add]
  have hK₀ : J ∘L (J† ∘L K₀ ∘L J) ∘L J† = K₀ := by
    ext y : 1
    simp only [K₀, comp_apply, smul_apply, map_smul, sum_apply, map_sum, hJleft]
  exact norm_evolution_sub_le_of_stages L hLL Ksel hc U₁ U₂ hU₂ _ _ _ hsum β₁ ‖B‖ Γ γ
    (hGsa.adjoint_conj L) ((isSelfAdjoint_blockDiag hκsa).adjoint_conj L) hlow hG₀ hG₁
    (norm_adjoint_comp_comp_le hLL B) h4₂ J hJJ K₀ hK₀ hKX D₁ _ hζ D
    (by simp only [D, ← hLD, comp_assoc]) t

end CftAnyons.Selector
