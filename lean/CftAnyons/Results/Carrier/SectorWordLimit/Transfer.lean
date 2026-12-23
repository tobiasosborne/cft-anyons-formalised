/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HeatReducingSubspace
public import CftAnyons.ForMathlib.IntertwiningIsometry
public import CftAnyons.ForMathlib.IsometryTransfer
public import CftAnyons.Results.Carrier.TraceNorm

/-!
# From the word sectors to the ring and from the data to the spins

Let `J` be an isometry from a space `F` to a space `G`, let `H` be self-adjoint on `G` and let
`H J = J L`. Estimates that compare `L` on `F` with an operator `K'` on a space `S` through a
contraction `Ψ : S → F` become estimates that compare `H` with `K` on a space `T` through
`J Ψ E`, where the isometry `E : T → S` intertwines `K'` with `K`. The part of `G` off the range of
`J` enters by a lower bound of `H` there.

## Main results

* `CftAnyons.Selector.traceNorm_exp_comp_off_range_le`: the heat off the range.
* `CftAnyons.Selector.traceNorm_heat_transfer`: the heat.
* `CftAnyons.Selector.norm_evolution_transfer`: the evolution.
* `CftAnyons.Selector.band_transfer`: the low band.
-/

@[expose] public section

open ContinuousLinearMap Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons.Selector

variable {G F S T : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  {J : F →L[ℂ] G} {H : G →L[ℂ] G} {L : F →L[ℂ] F}

/-- The heat of `H` off the range of an isometry that intertwines it, where `H` is at least `μ`.
`module: sector-word-limit.heat` -/
theorem traceNorm_exp_comp_off_range_le (hH : IsSelfAdjoint H) (hHJ : H ∘L J = J ∘L L)
    (hJ : J† ∘L J = 1) {μ : ℝ} (hμ : ∀ r, (J†) r = 0 → μ * ‖r‖ ^ 2 ≤ (⟪r, H r⟫_ℂ).re) {t : ℝ}
    (ht : 0 ≤ t) :
    traceNorm (NormedSpace.exp (-t • H) ∘L (1 - J ∘L J†)) ≤
      finrank ℂ G * Real.exp (-t * μ) := by
  have hP : IsStarProjection (J ∘L J†) := by
    refine ⟨?_, ?_⟩
    · calc (J ∘L J†) ∘L (J ∘L J†) = J ∘L (J† ∘L J) ∘L J† := rfl
        _ = _ := by rw [hJ]; rfl
    · rw [isSelfAdjoint_iff, star_eq_adjoint, adjoint_comp, adjoint_adjoint]
  have hc : Commute H (1 - J ∘L J†) :=
    (Commute.one_right H).sub_right (commute_comp_adjoint_of_comp_eq hH hHJ hJ)
  have hnn := exp_neg_smul_comp_nonneg hH hP.one_sub hc t
  refine le_of_eq_of_le ?_ (re_trace_exp_neg_smul_comp_le hH hP.one_sub hc (fun x ↦ ?_) ht)
  · rw [← traceNorm_of_nonneg _ hnn, Complex.ofReal_re]
  · exact hμ _ (adjoint_apply_sub_apply hJ x)

/-- The conjugation with a contraction does not increase the trace norm. -/
private theorem traceNorm_conj_le {V : F →L[ℂ] G} (hV : ‖V‖ ≤ 1)
    (A : F →L[ℂ] F) : traceNorm (V ∘L A ∘L V†) ≤ traceNorm A := by
  refine (traceNorm_comp_comp_le _ _ _).trans ?_
  rw [(adjoint (𝕜 := ℂ) (E := F) (F := G)).norm_map]
  have h0 := traceNorm_nonneg A
  exact (mul_le_of_le_one_right (by positivity) hV).trans (mul_le_of_le_one_left h0 hV)

/-- The heat of `H` compared with that of `K`, from the comparison of `L` with `K'` on the range of
the isometry `J`, the comparison of `K'` with `K` and the heat of `H` off the range.
`module: sector-word-limit.heat` -/
theorem traceNorm_heat_transfer (hHJ : H ∘L J = J ∘L L) (hJ : J† ∘L J = 1) {Ψ : S →L[ℂ] F}
    {E : T →L[ℂ] S} {P K' : S →L[ℂ] S} {K : T →L[ℂ] T} (hΨ : ‖Ψ‖ ≤ 1) (hΨP : Ψ ∘L P = Ψ)
    {t b₁ b₂ b₃ : ℝ}
    (h₁ : traceNorm (NormedSpace.exp (-t • L) - Ψ ∘L NormedSpace.exp (-t • K') ∘L Ψ†) ≤ b₁)
    (h₂ : traceNorm (P ∘L NormedSpace.exp (-t • K') - E ∘L NormedSpace.exp (-t • K) ∘L E†) ≤ b₂)
    (h₃ : traceNorm (NormedSpace.exp (-t • H) ∘L (1 - J ∘L J†)) ≤ b₃) :
    traceNorm (NormedSpace.exp (-t • H) -
      (J ∘L Ψ ∘L E) ∘L NormedSpace.exp (-t • K) ∘L (J ∘L Ψ ∘L E)†) ≤ b₁ + b₂ + b₃ := by
  have hexp : NormedSpace.exp (-t • H) ∘L J = J ∘L NormedSpace.exp (-t • L) :=
    exp_comp_eq_comp_exp (by rw [smul_comp, comp_smul, hHJ])
  have hsplit : NormedSpace.exp (-t • H) -
      (J ∘L Ψ ∘L E) ∘L NormedSpace.exp (-t • K) ∘L (J ∘L Ψ ∘L E)† =
      J ∘L (NormedSpace.exp (-t • L) - Ψ ∘L NormedSpace.exp (-t • K') ∘L Ψ†) ∘L J† +
        (J ∘L Ψ) ∘L (P ∘L NormedSpace.exp (-t • K') - E ∘L NormedSpace.exp (-t • K) ∘L E†) ∘L
          (J ∘L Ψ)† + NormedSpace.exp (-t • H) ∘L (1 - J ∘L J†) := by
    ext x
    have e₁ (y : F) : NormedSpace.exp (-t • H) (J y) = J (NormedSpace.exp (-t • L) y) :=
      DFunLike.congr_fun hexp y
    have e₂ (y : S) : Ψ (P y) = Ψ y := DFunLike.congr_fun hΨP y
    simp only [adjoint_comp, sub_apply, add_apply, comp_apply, map_sub, one_apply_eq_self, e₁, e₂]
    abel
  have hJ₁ : ‖J‖ ≤ 1 := opNorm_le_one_of_adjoint_comp hJ
  rw [hsplit]
  refine (traceNorm_add_le _ _).trans (add_le_add ((traceNorm_add_le _ _).trans (add_le_add ?_ ?_))
    h₃)
  · exact (traceNorm_conj_le hJ₁ _).trans h₁
  · exact (traceNorm_conj_le (opNorm_comp_le_one hJ₁ hΨ) _).trans h₂

/-- The evolution of `H` compared with that of `K`, from the comparison of `L` with `K'`.
`module: sector-word-limit.evolution` -/
theorem norm_evolution_transfer (hHJ : H ∘L J = J ∘L L) (hJ : J† ∘L J = 1) {Ψ : S →L[ℂ] F}
    {E : T →L[ℂ] S} {K' : S →L[ℂ] S} {K : T →L[ℂ] T} (hE : E† ∘L E = 1) (hKE : K' ∘L E = E ∘L K)
    {u : ℂ} {ε : ℝ}
    (h : ‖NormedSpace.exp (u • L) ∘L Ψ - Ψ ∘L NormedSpace.exp (u • K')‖ ≤ ε) :
    ‖NormedSpace.exp (u • H) ∘L (J ∘L Ψ ∘L E) - (J ∘L Ψ ∘L E) ∘L NormedSpace.exp (u • K)‖ ≤ ε := by
  have hexp : NormedSpace.exp (u • H) ∘L J = J ∘L NormedSpace.exp (u • L) :=
    exp_comp_eq_comp_exp (by rw [smul_comp, comp_smul, hHJ])
  have hexp' : NormedSpace.exp (u • K') ∘L E = E ∘L NormedSpace.exp (u • K) :=
    exp_comp_eq_comp_exp (by rw [smul_comp, comp_smul, hKE])
  refine norm_comp_sub_comp_le (V := J ∘L Ψ) (opNorm_le_one_of_adjoint_comp hE) hexp' ?_
  have e : NormedSpace.exp (u • H) ∘L (J ∘L Ψ) - (J ∘L Ψ) ∘L NormedSpace.exp (u • K') =
      J ∘L (NormedSpace.exp (u • L) ∘L Ψ - Ψ ∘L NormedSpace.exp (u • K')) := by
    rw [← comp_assoc, hexp, comp_assoc, comp_assoc, comp_sub]
  rw [e]
  exact (opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (opNorm_le_one_of_adjoint_comp hJ)).trans h)

/-- A low band `W` of `L` gives the low band `J W` of `H`, if `H` is at least `μ` off the range of
`J`. `module: sector-word-limit.band` -/
theorem band_transfer (hH : IsSelfAdjoint H) (hHJ : H ∘L J = J ∘L L) (hJ : J† ∘L J = 1) {μ a : ℝ}
    (hμ : ∀ r, (J†) r = 0 → μ * ‖r‖ ^ 2 ≤ (⟪r, H r⟫_ℂ).re) (ha : a ≤ μ) {Φ W : S →L[ℂ] F}
    {D : S →L[ℂ] S} {ε : ℝ} (hW : W† ∘L W = 1) (hc : Commute L (W ∘L W†)) (hnear : ‖W - Φ‖ ≤ ε)
    (hcompr : ‖W† ∘L L ∘L W - D‖ ≤ ε)
    (hgap : ∀ x ∈ W.rangeᗮ, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, L x⟫_ℂ) :
    (J ∘L W)† ∘L (J ∘L W) = 1 ∧ Commute H ((J ∘L W) ∘L (J ∘L W)†) ∧ ‖J ∘L W - J ∘L Φ‖ ≤ ε ∧
      ‖(J ∘L W)† ∘L H ∘L (J ∘L W) - D‖ ≤ ε ∧
      ∀ x ∈ (J ∘L W).rangeᗮ, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H x⟫_ℂ := by
  have hcompr' : (J ∘L W)† ∘L H ∘L (J ∘L W) = W† ∘L L ∘L W := by
    calc _ = W† ∘L J† ∘L (H ∘L J) ∘L W := by rw [adjoint_comp]; rfl
      _ = W† ∘L (J† ∘L J) ∘L L ∘L W := by rw [hHJ]; rfl
      _ = _ := by rw [hJ]; rfl
  have hWW : (J ∘L W)† ∘L (J ∘L W) = 1 := by
    calc _ = W† ∘L (J† ∘L J) ∘L W := by rw [adjoint_comp]; rfl
      _ = _ := by rw [hJ]; exact hW
  refine ⟨hWW, ?_, ?_, hcompr' ▸ hcompr, fun x hx ↦ ?_⟩
  · refine commute_comp_adjoint_of_comp_eq (L := W† ∘L L ∘L W) hH ?_ hWW
    have e : L ∘L W = W ∘L W† ∘L L ∘L W := by
      calc L ∘L W = L ∘L W ∘L (W† ∘L W) := by rw [hW]; rfl
        _ = (L * (W ∘L W†)) ∘L W := rfl
        _ = ((W ∘L W†) * L) ∘L W := by rw [hc.eq]
        _ = _ := rfl
    rw [← comp_assoc, hHJ, comp_assoc, comp_assoc, ← e]
  · rw [← comp_sub]
    exact (opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (opNorm_le_one_of_adjoint_comp hJ)).trans hnear)
  · have h₁ := hgap ((J†) x) ((Submodule.mem_orthogonal _ _).2 (by
      rintro _ ⟨y, rfl⟩
      rw [adjoint_inner_right]
      exact (Submodule.mem_orthogonal _ _).1 hx _ ⟨y, rfl⟩))
    have h₂ := hμ _ (adjoint_apply_sub_apply hJ x)
    rw [inner_apply_eq_add_of_comp_eq hH hHJ hJ x, norm_sq_eq_add_of_adjoint_comp_self hJ x,
      mul_add, map_add]
    exact add_le_add h₁ ((mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans h₂)

end CftAnyons.Selector
