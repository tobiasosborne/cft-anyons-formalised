/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate
public import CftAnyons.Results.Carrier.ProgramCompression
public import CftAnyons.Results.Carrier.SectorWordLimit.Constants
public import CftAnyons.Results.Carrier.SelectorBand

/-!
# The clock selector with the program of one energy

The heat, the time evolution and the low band of the clock selector are used for path charts whose
branch reaches the last site and whose program sits on the last branch word of the selected
candidate, where it is `Z / δ ^ 2` times an operator `K` that lives on `⋂_k Y_k`. Then the program
compressed to the kernel vectors is `K` at every site, and `K` is the operator with which the
selector is compared. With `n` sites, the hop amplitude `n⁻²`, the weights `n ^ 108` and `n ^ 40`
and a program of norm at most `2 n ^ 6` all errors are at most `C / n`.

## Main results

* `CftAnyons.Selector.inner_kernelVec_blockDiag_of_lastBranch`: the energy of the kernel vectors.
* `CftAnyons.Selector.exists_selector_program_bounds`: heat, evolution and band.
-/

@[expose] public section

open ContinuousLinearMap Module CftAnyons.UnitChart
open scoped InnerProduct InnerProductSpace TensorProduct

namespace CftAnyons.Selector

/-- The program on the last branch word is `Z / δ ^ 2` times `K` there and vanishes on all other
path words of the candidate `q`, so the energy of a kernel vector is that of its spin.
`module: sector-word-limit.heat` -/
theorem inner_kernelVec_blockDiag_of_lastBranch
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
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
    [FiniteDimensional ℂ S] (hn : 2 ≤ n) (hδ : 0 < δ) {i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q}
    {j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q} {Y : Fin (n - 1) → Submodule ℂ S}
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) (n - 1) le_rfl Y)
    (z : Q) {f₀ : F₀ z} {g₀ : G₀ z} (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ z g₀ = i₀ z f₀)
    {κ : ∀ w, F w →L[ℂ] F w} {K : S →L[ℂ] S}
    (hκ : ∀ (j : Fin n) (k : Fin (n - 1)), (k : ℕ) + 2 = n →
      ∀ x : F (clockPathWord z j (.branch (Fin.castLE le_rfl k))),
        ((c z).branch j k (κ _ x) : F₀ z ⊗[ℂ] S) =
          (((1 + ((n : ℝ) + (n - 1 : ℕ)) * δ ^ 2) / δ ^ 2 : ℝ) : ℂ) •
            K.toLinearMap.lTensor (F₀ z) ((c z).branch j k x : F₀ z ⊗[ℂ] S))
    (hκ₀ : ∀ (j : Fin n) (u : ClockStep n),
      (∀ k : Fin (n - 1), (k : ℕ) + 2 = n → u ≠ .branch k) → κ (clockPathWord z j u) = 0)
    (j : Fin n) (v v' : ↥(⨅ k, Y k)) :
    ⟪(c z).kernelVec f₀ g₀ j v', blockDiag κ ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
      ⟪(v' : S), K v⟫_ℂ := by
  refine kernelVec_compression_of_head δ α β i₀ j₀ (n - 1) le_rfl Y c z f₀ g₀ hf₀ hg₀ hδ κ hn
    (by omega) (fun _ ↦ K) (fun j ↦ ⟨hκ₀ j _ (by simp), hκ₀ j _ (by simp), fun y ↦
      hκ₀ j _ (by simp)⟩) (fun j k hk ↦ hκ₀ j _ fun k' hk' h ↦ hk ?_) (fun j k hk v v' ↦ ?_) j v v'
  · obtain rfl : k = k' := by simpa using h
    exact hk'
  · set x := ((c z).branch j k).symm
      ⟨(Y k).subtype.lTensor (F₀ z) (f₀ ⊗ₜ ⟨(v : S), (iInf_le Y k) v.2⟩),
        LinearMap.mem_range_self _ _⟩ with hx
    have hu : κ _ x = ((c z).branch j k).symm ((c z).branch j k (κ _ x)) :=
      (LinearIsometryEquiv.symm_apply_apply _ _).symm
    have hx' : ((c z).branch j k x : F₀ z ⊗[ℂ] S) = f₀ ⊗ₜ (v : S) := by
      rw [hx, LinearIsometryEquiv.apply_symm_apply]
      simp
    rw [hu]
    refine (ClockPathChart.inner_branch_symm_apply_apply ((c z).branch j k) _ _).trans ?_
    have e : ((c z).branch j k (κ _ x) : F₀ z ⊗[ℂ] S) = _ := (hκ j k hk x).trans (by rw [hx'])
    refine (congrArg (fun t ↦ ⟪f₀ ⊗ₜ[ℂ] (v' : S), t⟫_ℂ) e).trans ?_
    rw [LinearMap.lTensor_tmul, inner_smul_right, TensorProduct.inner_tmul,
      inner_self_eq_norm_sq_to_K, hf₀]
    simp

/-- The average over the sites of an operator that lives on a subspace. -/
private theorem average_eq {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {n : ℕ}
    (hn : n ≠ 0) {P K : S →L[ℂ] S} (hPK : P ∘L K = K) (hKP : K ∘L P = K) :
    (n : ℂ)⁻¹ • ∑ _j : Fin n, P ∘L K ∘L P = K := by
  rw [hKP, hPK, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

/-- The heat, the evolution and the band of the clock selector with `n` sites, the hop amplitude
`n⁻²`, the weights `n ^ 108` and `n ^ 40` and the program of an operator `K` that lives on
`⋂_k Y_k`. The numbers `n₀` and `C` depend on the constant `σ` of the test only.
`module: sector-word-limit.heat` -/
theorem exists_selector_program_bounds {σ : ℝ} (hσ : 0 < σ) :
    ∃ (n₀ : ℕ) (C : ℝ), 8 ≤ n₀ ∧ 0 ≤ C ∧ ∀ {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
      {F : (Fin n → ClockLetter Q n) → Type*}
      [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
      [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)]
      {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
      [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
      (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
      {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
      [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
      [∀ q, InnerProductSpace ℂ (M₀ q)] [∀ q, FiniteDimensional ℂ (M₀ q)]
      [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ (G₀ q)]
      [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
      [FiniteDimensional ℂ S] (_ : n₀ ≤ n) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q)
      (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q) (Y : Fin (n - 1) → Submodule ℂ S)
      (c : ∀ q, ClockPathChart ((n : ℝ) ^ 2)⁻¹ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) (n - 1)
        le_rfl Y)
      (_ : ∀ q f g, ∃ f' g', i₀ q f' = j₀ q g' ∧
        σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2)
      (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (_ : ‖f₀‖ = 1) (_ : j₀ z g₀ = i₀ z f₀)
      (_ : ∀ f g, i₀ z f = j₀ z g → ∃ a : ℂ, f = a • f₀)
      (_ : ∀ q, q ≠ z → ∀ f g, i₀ q f = j₀ q g → f = 0)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
      (_ : ∀ e, ‖h e‖ ≤ 1) (θ : ℂ) (_ : p z ^ n * θ = 1)
      (_ : ∀ (e : HopEdge Q n) (j : Fin n), e.src = clockPathWord z j .idle → ∀ v : ↥(⨅ k, Y k),
        (blockOp e.src e.tgt (h e)
          (PiLp.single 2 (clockPathWord z j .idle) ((c z).idle j |>.symm (f₀ ⊗ₜ (v : S)))))
            (clockPathWord z (finRotate n j) .idle) =
          ((c z).idle (finRotate n j)).symm ((if (j : ℕ) + 1 = n then θ else 1) • (f₀ ⊗ₜ (v : S))))
      (κ : ∀ w, F w →L[ℂ] F w) (_ : ∀ w, IsSelfAdjoint (κ w)) (K : S →L[ℂ] S)
      (_ : ∀ (j : Fin n) (k : Fin (n - 1)), (k : ℕ) + 2 = n →
        ∀ x : F (clockPathWord z j (.branch (Fin.castLE le_rfl k))),
          ((c z).branch j k (κ _ x) : F₀ z ⊗[ℂ] S) =
            ((clockNorm n / (((n : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) •
              K.toLinearMap.lTensor (F₀ z) ((c z).branch j k x : F₀ z ⊗[ℂ] S))
      (_ : ∀ (j : Fin n) (u : ClockStep n),
        (∀ k : Fin (n - 1), (k : ℕ) + 2 = n → u ≠ .branch k) → κ (clockPathWord z j u) = 0),
      let L := ((n : ℝ) ^ 2) ^ 54 • clockSelector ((n : ℝ) ^ 2)⁻¹ α β +
        ((n : ℝ) ^ 2) ^ 20 • (markHopping p h - (2 * (1 - (clockNorm n)⁻¹)) • 1) + blockDiag κ
      let J := (⨅ k, Y k).subtypeL
      let Φ := (c z).idleEmbedding f₀ (p z)
      let Ψ := Φ ∘L adjoint J
      ‖blockDiag κ‖ ≤ 2 * (n : ℝ) ^ 6 →
      (J ∘L adjoint J) ∘L K = K → K ∘L (J ∘L adjoint J) = K →
      (∀ {t r τ : ℝ}, 0 < t → 8 / t ≤ n → C ≤ n → -r • (J ∘L adjoint J) ≤ K →
        (finrank ℂ (PiLp 2 F) : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) →
        (LinearMap.trace ℂ S (NormedSpace.exp (-(t / 2) • K) : S →L[ℂ] S)).re -
          ((finrank ℂ S : ℝ) - finrank ℂ ↥(⨅ k, Y k)) ≤ τ → 0 ≤ τ →
        traceNorm (NormedSpace.exp (-t • L) - Ψ ∘L NormedSpace.exp (-t • K) ∘L adjoint Ψ) ≤
          (1 + C * (t * Real.exp (t * (r / 2 + 1)) + 2 * Real.exp (t * r / 2)) * τ) / n) ∧
      (∀ t : ℝ, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • L) ∘L Ψ -
        Ψ ∘L NormedSpace.exp (((t : ℂ) * Complex.I) • K)‖ ≤ C * (2 + |t|) / n) ∧
      ∃ W : ↥(⨅ k, Y k) →L[ℂ] PiLp 2 F, adjoint W ∘L W = 1 ∧ Commute L (W ∘L adjoint W) ∧
        ‖W - Φ‖ ≤ C / n ∧ ‖adjoint W ∘L L ∘L W - adjoint J ∘L K ∘L J‖ ≤ C / n ∧
        ∀ x ∈ W.rangeᗮ, (n : ℝ) ^ 36 / 4 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, L x⟫_ℂ := by
  obtain ⟨n₀, C, h8, hC, hconst⟩ := exists_ringConstants hσ
  refine ⟨n₀, C, h8, hC, ?_⟩
  intro Q _ _ n F _ _ _ _ M _ _ _ _ α β F₀ M₀ G₀ _ _ _ _ _ _ _ _ _ S _ _ _
    hn i₀ j₀ Y c hi z f₀ g₀ hf₀ hg₀ hz hq p hp h hh θ hpθ hhop κ hκsa K hκ hκ₀ L J Φ Ψ hB hPK hKP
  have hn8 : 8 ≤ n := h8.trans hn
  have hx8 : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hx : (0 : ℝ) < n := by linarith
  have hn2 : 2 ≤ n := by omega
  have hδ : 0 < ((n : ℝ) ^ 2)⁻¹ := by positivity
  have hδ' : ((n : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨h₁, h₂, hgap, hE₀, hE, hη₀, hη⟩ := hconst n _ hn (norm_nonneg _) hB
  have hker := inner_kernelVec_blockDiag_of_lastBranch hn2 hδ c z hf₀ hg₀ hκ hκ₀
  have hav : (n : ℂ)⁻¹ • ∑ _j : Fin n, J ∘L adjoint J ∘L K ∘L J ∘L adjoint J = K :=
    average_eq (by omega) hPK hKP
  refine ⟨fun {t r τ} ht htn hCn hr hdim hτ hτ₀ ↦ ?_, fun t ↦ ?_, ?_⟩
  · have key := traceNorm_heat_sub_le _ α β hn2 hδ hδ' i₀ j₀ _ le_rfl Y c σ hσ hi z f₀ g₀ hf₀ hg₀
      hz hq p hp h hh θ hpθ hhop κ hκsa (fun _ ↦ K) hker (((n : ℝ) ^ 2) ^ 54) (((n : ℝ) ^ 2) ^ 20)
      (by positivity) (by positivity) r t ht.le h₁ h₂
    rw [hav] at key
    refine (key hr).trans ?_
    have hd₀ : (0 : ℝ) ≤ finrank ℂ ↥(⨅ k, Y k) := Nat.cast_nonneg _
    have htail := (mul_le_mul_of_nonneg_right (sub_le_self _ hd₀) (Real.exp_nonneg _)).trans
      (dim_mul_exp_le hx8 ht htn hdim hgap)
    exact heat_error_le ht hx hCn hE₀ hE hη₀ hη htail hτ hτ₀
  · have key := norm_evolution_sub_le _ α β hn2 hδ hδ' i₀ j₀ _ le_rfl Y c σ hσ hi z f₀ g₀ hf₀ hg₀
      hz hq p hp h hh θ hpθ hhop κ hκsa (fun _ ↦ K) hker (((n : ℝ) ^ 2) ^ 54) (((n : ℝ) ^ 2) ^ 20)
      (by positivity) (by positivity) (-t) h₁ h₂
    rw [hav] at key
    simp only [Complex.ofReal_neg, neg_neg, abs_neg] at key
    refine key.trans ?_
    calc _ ≤ 2 * (C / n) + |t| * (C / n) := by gcongr
      _ = _ := by ring
  · have key := exists_band _ α β hn2 hδ hδ' i₀ j₀ _ le_rfl Y c σ hσ hi z f₀ g₀ hf₀ hg₀
      hz hq p hp h hh θ hpθ hhop κ hκsa (fun _ ↦ K) hker (((n : ℝ) ^ 2) ^ 54) (((n : ℝ) ^ 2) ^ 20)
      (by positivity) (by positivity) h₁ h₂
    rw [hav] at key
    obtain ⟨W, hW, hc, hd, hk, hg⟩ := key
    exact ⟨W, hW, hc, hd.trans hη, hk.trans hE, fun x hx ↦
      (mul_le_mul_of_nonneg_right hgap (sq_nonneg _)).trans (hg x hx)⟩

end CftAnyons.Selector
