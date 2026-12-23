/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.IsingChainEmbedding
public import CftAnyons.Defs.FockRepresentation
import CftAnyons.Results.Fermion.FockIsometry
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.IsingChainMajoranas
import CftAnyons.Results.Fermion.IsingChainVacua
import CftAnyons.Results.Fermion.MajoranaRing
import CftAnyons.Results.Fermion.PeriodicMajoranaRing

/-!
# The spin chain compared with two Majorana branches

The Jordan–Wigner operators of a chain of `2 r` spins are the fields of two Fock representations of
the modes of a Majorana ring: one for the ring with the seam and one for the ring without a seam.
The spin flip is the parity of the first and minus the parity of the second. So its two eigenspaces
are the even parts of the two representations, and second quantisation maps each of them into the
even part of the Fock space of two branches.

## Main result

* `CftAnyons.exists_isingChainEmbedding`: the comparison isometry of one chain.
-/

public section

open ContinuousLinearMap

namespace CftAnyons

/-- Second quantisation of an isometry `u`, restricted to the eigenspace `1` of the parity `Q` and
extended by zero to the eigenspace `-1`. -/
private theorem exists_sector {h h₀ E F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₀] [InnerProductSpace ℂ h₀]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {c₀ : h₀ →ₗ[ℝ] (E →L[ℂ] E)} {Ω₀ : E} (hc₀ : IsFockRep c₀ Ω₀) (u : h₀ →ₗᵢ[ℂ] h)
    {Q : E →L[ℂ] E} (hQ : Q * Q = 1) (hΩ : Q Ω₀ = Ω₀) (hQc : ∀ f, Q * c₀ f = -(c₀ f * Q)) :
    ∃ W : E →ₗ[ℂ] H, (∀ ξ, ‖W ξ‖ = ‖(2⁻¹ : ℂ) • (ξ + Q ξ)‖) ∧ (∀ ξ, W (Q ξ) = W ξ) ∧
      (∀ f g ξ, j (W (c₀ f (c₀ g ξ))) = c (u f) (c (u g) (j (W ξ)))) ∧ j (W Ω₀) = Ω := by
  obtain ⟨U, ⟨hUΩ, hUc⟩, -⟩ := hc₀.existsUnique_linearIsometry hc u
  obtain ⟨K, _, _, _, j₀, hj₀⟩ := hc₀.exists_isEvenPart
  obtain ⟨W₀, hW₀, -⟩ := hj₀.existsUnique_linearIsometry hj u hUΩ hUc
  have hQQ (ξ : E) : Q (Q ξ) = ξ := DFunLike.congr_fun hQ ξ
  have hQc' (f : h₀) (ξ : E) : Q (c₀ f ξ) = -c₀ f (Q ξ) := DFunLike.congr_fun (hQc f) ξ
  have h (ξ : E) : ∃ η, j η = U ((2⁻¹ : ℂ) • (ξ + Q ξ)) := by
    obtain ⟨κ, hκ⟩ := (hc₀.mem_range_iff hj₀ hΩ hQc ((2⁻¹ : ℂ) • (ξ + Q ξ))).1.mpr (by
      rw [map_smul, map_add, hQQ, add_comm])
    exact ⟨W₀ κ, by rw [hW₀, hκ]⟩
  choose W hW using h
  refine ⟨⟨⟨W, fun ξ η ↦ j.injective ?_⟩, fun z ξ ↦ j.injective ?_⟩, fun ξ ↦ ?_,
    fun ξ ↦ j.injective ?_, fun f g ξ ↦ ?_, ?_⟩
  · rw [map_add, hW, hW, hW, ← map_add, map_add Q]
    congr 1
    module
  · rw [RingHom.id_apply, map_smul, hW, hW, ← map_smul, map_smul Q]
    congr 1
    module
  · rw [← U.norm_map, ← hW, j.norm_map]
    rfl
  · change j (W _) = j (W _)
    rw [hW, hW, hQQ, add_comm]
  · change j (W _) = c _ (c _ (j (W _)))
    rw [hW, hW, ← hUc, ← hUc, hQc', hQc', map_neg, neg_neg]
    simp only [map_add, map_smul]
  · change j (W _) = Ω
    rw [hW, hΩ, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, hUΩ]

/-- An operator that anticommutes with fields spanning the one-particle space over the real numbers
anticommutes with every field. -/
theorem anticomm_of_span {h E : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {c : h →ₗ[ℝ] (E →L[ℂ] E)} {Q : E →L[ℂ] E}
    {s : Set h} (hs : Submodule.span ℝ s = ⊤) (hQ : ∀ f ∈ s, Q * c f = -(c f * Q)) (f : h) :
    Q * c f = -(c f * Q) := by
  induction hs.ge (Submodule.mem_top (x := f)) using Submodule.span_induction with
  | mem f hf => exact hQ f hf
  | zero => simp
  | add f g _ _ hf hg => rw [map_add, mul_add, hf, hg, add_mul, neg_add]
  | smul a f _ hf => rw [map_smul, mul_smul_comm, hf, smul_mul_assoc, smul_neg]

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- The space of the chain of `2 r` spins embeds into two copies of the even part of the Fock space
of two branches. The spin flip becomes the sign of the copy, and products of two Jordan–Wigner
operators become products of two fields of the ring with the seam in the first copy, and of the ring
without a seam in the second. `module: ising-chain-sectors.embedding` -/
theorem exists_isingChainEmbedding (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (r : ℕ) [NeZero (2 * r)] :
    ∃ V : SpinWords (2 * r) 2 →ₗᵢ[ℂ] WithLp 2 (H × H), IsIsingChainEmbedding c Ω j r V := by
  have h4 : 2 * (2 * r) = 4 * r := by ring
  obtain ⟨hsa, hγ, hirr, hPs, hPP, hPγ⟩ := chainMajorana_relations (2 * r)
  rw [h4] at hsa hγ hirr hPγ
  set P := spinString (2 * r) (2 * r) with hP
  obtain ⟨c₀, Ω₀, hc₀, h₀⟩ := exists_isFockRep_majoranaSite hsa hγ hirr
  obtain ⟨c₁, Ω₁, hc₁, h₁⟩ := exists_isFockRep_majoranaPeriodicSite hsa hγ hirr
  have hPΩ₀ : P Ω₀ = Ω₀ := spinString_vacuum hc₀ h₀
  have hPΩ₁ : P Ω₁ = -Ω₁ := spinString_periodicVacuum hc₁ h₁
  have hPc₀ := anticomm_of_span (c := c₀) (Q := P) (span_majoranaSite r) (by
    rintro _ ⟨x, hx, rfl⟩
    rw [h₀ x hx, hPγ x hx])
  have hPc₁ := anticomm_of_span (c := c₁) (Q := P) (span_majoranaPeriodicSite r) (by
    rintro _ ⟨x, hx, rfl⟩
    rw [h₁ x hx, hPγ x hx])
  obtain ⟨W₀, hn₀, hQ₀, hW₀, hΩ₀⟩ :=
    exists_sector hc hj hc₀ (majoranaRingEmbedding r) hPP hPΩ₀ hPc₀
  obtain ⟨W₁, hn₁, hQ₁, hW₁, hΩ₁⟩ :=
    exists_sector hc hj hc₁ (majoranaRingEmbedding r) (Q := -P) (by rw [neg_mul_neg, hPP])
      (by rw [neg_apply, hPΩ₁, neg_neg]) fun f ↦ by rw [neg_mul, hPc₁, mul_neg]
  have hPn (ξ) : ‖P ξ‖ = ‖ξ‖ := by
    have h : inner ℂ (P ξ) (P ξ) = inner ℂ ξ ξ :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hPs) ξ (P ξ)).trans
        (congrArg _ (DFunLike.congr_fun hPP ξ))
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h, ← norm_eq_sqrt_re_inner]
  have hQ₁' (ξ) : W₁ (P ξ) = -W₁ ξ := by
    rw [← hQ₁ ξ, neg_apply, map_neg, neg_neg]
  let V : SpinWords (2 * r) 2 →ₗᵢ[ℂ] WithLp 2 (H × H) :=
    ⟨(WithLp.linearEquiv 2 ℂ (H × H)).symm.toLinearMap ∘ₗ W₀.prod W₁, fun ξ ↦ by
      change ‖WithLp.toLp 2 (W₀ ξ, W₁ ξ)‖ = ‖ξ‖
      have h := parallelogram_law_with_norm ℂ ξ (P ξ)
      rw [hPn] at h
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      change ‖W₀ ξ‖ ^ 2 + ‖W₁ ξ‖ ^ 2 = _
      rw [hn₀, hn₁, neg_apply, ← sub_eq_add_neg, norm_smul, norm_smul, norm_inv,
        RCLike.norm_ofNat]
      linear_combination h / 4⟩
  have hV (ξ) : V ξ = WithLp.toLp 2 (W₀ ξ, W₁ ξ) := rfl
  refine ⟨V, fun ξ ↦ ?_, fun x hx y hy ξ ↦ ?_, fun x hx y hy ξ ↦ ?_, ⟨Ω₀, hΩ₀, ?_⟩,
    ⟨Ω₁, ?_, hΩ₁⟩⟩
  · rw [hV, hV, hQ₀, hQ₁']
    rfl
  · rw [← h₀ x hx, ← h₀ y hy]
    exact hW₀ _ _ ξ
  · rw [← h₁ x hx, ← h₁ y hy]
    exact hW₁ _ _ ξ
  · refine norm_eq_zero.mp ((hn₁ Ω₀).trans ?_)
    simp [hPΩ₀]
  · refine norm_eq_zero.mp ((hn₀ Ω₁).trans ?_)
    simp [hPΩ₁]

end CftAnyons
