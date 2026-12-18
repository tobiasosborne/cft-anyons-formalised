/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.IsometryCompression
public import CftAnyons.ForMathlib.IsometryExtensionExp
public import CftAnyons.Results.Carrier.ReducingSector
public import CftAnyons.Results.Carrier.TwoStageHeat

/-!
# Lifting the two stages from a reducing sector

Let `L : H₁ → H` be an isometry onto a sector that reduces `T`, on which `L† T L = C + G + B`
satisfies the hypotheses of `module: two-stage-heat` with isometries `U₁ : K₁ → H₁`,
`U₂ : X → K₁` and a comparison map `D₁ : X → H₁`. Let `J : X → S` be an isometry and `K₀` an
operator on `S` living on the range of `J`, with `(U₁ U₂)† B (U₁ U₂) = J† K₀ J`. Then the heat and
the time evolution of `T` compare with those of `K₀` through `D = L D₁ J†`.

This is a part of `module: selector-assembly`, steps ⟨1⟩9 and ⟨1⟩10.
-/

@[expose] public section

open ContinuousLinearMap NormedSpace Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons.Selector

variable {H H₁ K₁ X S : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [FiniteDimensional ℂ K₁]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-- The heat of `T` compared with that of `K₀` through `D = L D₁ J†`, when the two stages hold on a
reducing sector. -/
theorem traceNorm_heat_sub_le_of_stages (L : H₁ →L[ℂ] H) (hL : L† ∘L L = 1) (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (hc : Commute T (L ∘L L†)) (μ : ℝ)
    (hμ : ∀ x ∈ (L : H₁ →ₗ[ℂ] H).rangeᗮ, μ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ)
    (U₁ : K₁ →L[ℂ] H₁) (U₂ : X →L[ℂ] K₁) (hU₂ : U₂† ∘L U₂ = 1)
    (C G B : H₁ →L[ℂ] H₁) (hsum : L† ∘L T ∘L L = C + G + B) (β b Γ γ : ℝ)
    (hG : IsSelfAdjoint G) (hB : IsSelfAdjoint B) (h₁ : LowBand U₁ C (G + B) β Γ)
    (hG₀ : (U₁† ∘L G ∘L U₁) ∘L (U₂ ∘L U₂†) = 0) (hG₁ : γ • (1 - U₂ ∘L U₂†) ≤ U₁† ∘L G ∘L U₁)
    (hb : ‖B‖ ≤ b) (hγ : 4 * (b + 8 * β ^ 2 / Γ) < γ) (J : X →L[ℂ] S) (hJ : J† ∘L J = 1)
    (K₀ : S →L[ℂ] S) (hK₀ : J ∘L (J† ∘L K₀ ∘L J) ∘L J† = K₀)
    (hKX : (U₁ ∘L U₂)† ∘L B ∘L (U₁ ∘L U₂) = J† ∘L K₀ ∘L J) (κ : ℝ)
    (hκ : -κ • (J ∘L J†) ≤ K₀) (D₁ : X →L[ℂ] H₁) (hD₁ : ‖D₁‖ ≤ 1) (ζ : ℝ)
    (hζ : ‖D₁ - U₁ ∘L U₂‖ ≤ ζ) (hfin : finrank ℂ X ≤ finrank ℂ H₁) (D : S →L[ℂ] H)
    (hD : D = L ∘L D₁ ∘L J†) (t : ℝ) (ht : 0 ≤ t) :
    let β' := b + 8 * β ^ 2 / Γ
    let ε := 8 * β ^ 2 / Γ + 8 * β' ^ 2 / γ
    let η := 4 * β / Γ + 4 * β' / γ + ζ
    traceNorm (exp (-t • T) - D ∘L exp (-t • K₀) ∘L D†) ≤
      ((finrank ℂ H : ℝ) - finrank ℂ X) * Real.exp (-t * min (min (Γ - β) (γ - β')) μ) +
      (t * ε * Real.exp (t * (κ / 2 + ε)) + 2 * η * Real.exp (t * κ / 2)) *
        ((LinearMap.trace ℂ S (exp (-(t / 2) • K₀) : S →L[ℂ] S)).re -
          ((finrank ℂ S : ℝ) - finrank ℂ X)) := by
  intro β' ε η
  have hJleft (v : X) : (J†) (J v) = v := DFunLike.congr_fun hJ v
  have hA (s : ℝ) : J ∘L (J† ∘L (s • K₀) ∘L J) ∘L J† = s • K₀ := by
    rw [smul_comp, comp_smul, smul_comp, comp_smul, hK₀]
  have hsm (s : ℝ) : J† ∘L (s • K₀) ∘L J = s • (J† ∘L K₀ ∘L J) := by
    rw [smul_comp, comp_smul]
  have hκX : -κ • (1 : X →L[ℂ] X) ≤ (U₁ ∘L U₂)† ∘L B ∘L (U₁ ∘L U₂) := by
    rw [hKX, le_def]
    have h1 := (le_def.mp hκ).adjoint_conj J
    convert h1 using 1
    ext v : 1
    simp only [sub_apply, comp_apply, smul_apply, one_apply_eq_self, map_sub, map_smul_of_tower,
      hJleft]
  have h2 := TwoStage.traceNorm_heat_sub_le U₁ U₂ hU₂ C G B β b Γ γ hG hB h₁ hG₀ hG₁ hb hγ κ hκX
    D₁ hD₁ ζ hζ t ht
  dsimp only at h2
  rw [hKX] at h2
  have hX := congrArg (· ∘L J) (adjoint_comp_exp_of_eq_comp_comp_adjoint hJ (-t • K₀) (hA (-t)))
  simp only [comp_assoc, hJ, hsm] at hX
  have hDexp : D ∘L exp (-t • K₀) ∘L D† =
      L ∘L (D₁ ∘L (J† ∘L exp (-t • K₀) ∘L J) ∘L D₁†) ∘L L† := by
    simp only [hD, adjoint_comp, adjoint_adjoint, comp_assoc]
  rw [hDexp, hX]
  refine (Sector.traceNorm_heat_sub_le L hL T hT hc μ hμ _ t ht).trans ?_
  rw [hsum]
  refine (add_le_add h2 le_rfl).trans ?_
  have hTr := trace_exp_of_eq_comp_comp_adjoint hJ (-(t / 2) • K₀) (hA _)
  rw [hsm] at hTr
  rw [hTr, Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.natCast_re,
    add_sub_cancel_right]
  have hH₁ : finrank ℂ H₁ ≤ finrank ℂ H :=
    LinearMap.finrank_le_finrank_of_injective (f := (L : H₁ →ₗ[ℂ] H))
      (L.isometry_iff_adjoint_comp_self.mpr hL).injective
  have hd₁ : (0 : ℝ) ≤ (finrank ℂ H₁ : ℝ) - finrank ℂ X := sub_nonneg.mpr (by exact_mod_cast hfin)
  have hd₂ : (0 : ℝ) ≤ (finrank ℂ H : ℝ) - finrank ℂ H₁ := sub_nonneg.mpr (by exact_mod_cast hH₁)
  have he₁ : Real.exp (-t * min (Γ - β) (γ - β')) ≤
      Real.exp (-t * min (min (Γ - β) (γ - β')) μ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr ht))
  have he₂ : Real.exp (-t * μ) ≤ Real.exp (-t * min (min (Γ - β) (γ - β')) μ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_right _ _) (neg_nonpos.mpr ht))
  nlinarith [mul_le_mul_of_nonneg_left he₁ hd₁, mul_le_mul_of_nonneg_left he₂ hd₂]

/-- The time evolution of `T` compared with that of `K₀` through `D = L D₁ J†`, when the two
stages hold on a reducing sector. -/
theorem norm_evolution_sub_le_of_stages (L : H₁ →L[ℂ] H) (hL : L† ∘L L = 1) (T : H →L[ℂ] H)
    (hc : Commute T (L ∘L L†)) (U₁ : K₁ →L[ℂ] H₁) (U₂ : X →L[ℂ] K₁) (hU₂ : U₂† ∘L U₂ = 1)
    (C G B : H₁ →L[ℂ] H₁) (hsum : L† ∘L T ∘L L = C + G + B) (β b Γ γ : ℝ)
    (hG : IsSelfAdjoint G) (hB : IsSelfAdjoint B) (h₁ : LowBand U₁ C (G + B) β Γ)
    (hG₀ : (U₁† ∘L G ∘L U₁) ∘L (U₂ ∘L U₂†) = 0) (hG₁ : γ • (1 - U₂ ∘L U₂†) ≤ U₁† ∘L G ∘L U₁)
    (hb : ‖B‖ ≤ b) (hγ : 4 * (b + 8 * β ^ 2 / Γ) < γ) (J : X →L[ℂ] S) (hJ : J† ∘L J = 1)
    (K₀ : S →L[ℂ] S) (hK₀ : J ∘L (J† ∘L K₀ ∘L J) ∘L J† = K₀)
    (hKX : (U₁ ∘L U₂)† ∘L B ∘L (U₁ ∘L U₂) = J† ∘L K₀ ∘L J) (D₁ : X →L[ℂ] H₁) (ζ : ℝ)
    (hζ : ‖D₁ - U₁ ∘L U₂‖ ≤ ζ) (D : S →L[ℂ] H) (hD : D = L ∘L D₁ ∘L J†) (t : ℝ) :
    let β' := b + 8 * β ^ 2 / Γ
    ‖exp ((-(t : ℂ) * Complex.I) • T) ∘L D - D ∘L exp ((-(t : ℂ) * Complex.I) • K₀)‖ ≤
      2 * (4 * β / Γ + 4 * β' / γ + ζ) + |t| * (8 * β ^ 2 / Γ + 8 * β' ^ 2 / γ) := by
  intro β'
  set w : ℂ := -(t : ℂ) * Complex.I
  have hA : J ∘L (J† ∘L (w • K₀) ∘L J) ∘L J† = w • K₀ := by
    rw [smul_comp, comp_smul, smul_comp, comp_smul, hK₀]
  have hsm : J† ∘L (w • K₀) ∘L J = w • (J† ∘L K₀ ∘L J) := by
    rw [smul_comp, comp_smul]
  have h2 := TwoStage.norm_evolution_sub_le U₁ U₂ hU₂ C G B β b Γ γ hG hB h₁ hG₀ hG₁ hb hγ D₁ ζ
    hζ t
  dsimp only at h2
  rw [hKX, ← hsum] at h2
  have hX := adjoint_comp_exp_of_eq_comp_comp_adjoint hJ (w • K₀) hA
  rw [hsm] at hX
  have hE := Sector.exp_comp_isometry L hL T hc w
  have hEL (Y : S →L[ℂ] H₁) : exp (w • T) ∘L (L ∘L Y) = L ∘L (exp (w • (L† ∘L T ∘L L)) ∘L Y) := by
    rw [← comp_assoc, hE, comp_assoc]
  rw [hD]
  simp only [comp_assoc]
  rw [hEL, hX, ← comp_assoc (exp _) D₁ (J†), ← comp_assoc D₁ (exp _) (J†), ← comp_sub,
    ← sub_comp]
  have hLn := norm_le_one_of_adjoint_comp_self hL
  have hJn : ‖J†‖ ≤ 1 :=
    (LinearIsometryEquiv.norm_map adjoint J).trans_le (norm_le_one_of_adjoint_comp_self hJ)
  calc _ ≤ ‖L‖ * (‖exp (w • (L† ∘L T ∘L L)) ∘L D₁ - D₁ ∘L exp (w • (J† ∘L K₀ ∘L J))‖ * ‖J†‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
          (norm_nonneg _))
    _ ≤ 1 * (‖exp (w • (L† ∘L T ∘L L)) ∘L D₁ - D₁ ∘L exp (w • (J† ∘L K₀ ∘L J))‖ * 1) := by
        gcongr
    _ ≤ _ := by
        rw [one_mul, mul_one]
        exact h2

end CftAnyons.Selector
