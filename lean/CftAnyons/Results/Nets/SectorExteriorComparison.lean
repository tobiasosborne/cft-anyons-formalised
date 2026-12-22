/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExteriorComparison
public import CftAnyons.Defs.MovingSector
import CftAnyons.ForMathlib.AddCircleLift
import CftAnyons.ForMathlib.StrongOperatorIntegral
import CftAnyons.Results.Nets.SectorExteriorComparison.Marginal
import CftAnyons.Results.Nets.SectorExteriorComparison.Operator
import CftAnyons.Results.Nets.SectorExteriorComparison.Readable
import CftAnyons.Results.Nets.SectorExteriorComparison.Transfer
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The explicit code of a sector has the exterior comparison with the code of the vacuum

Module `sector-exterior-comparison`. The unitaries that turn the moving vacuum into the moving
sector act near the cut `0` only. Read on a run of bins in the complement of an arc `I` and cut off
to positions `w` of the cut `0` near the middle `β` of the complement, they give contractions on the
words. Their matrix elements between the two codes converge to those of `∫ φ w • Y w`, where `φ` is
the cutoff and `Y w` a unitary from the vacuum space to that of the sector, which intertwines the
observables of `I`. The ranges of these averages span a dense subspace, since `Y β` is unitary and
`Y` is strongly continuous. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace CftAnyons.MovingSectorData

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

/-- **The averages are limits of exterior operators.** Let `Y w` be the unitaries from the vacuum
space that relate the reference isometries at the position `w` of the cut `0`, and let the turns
near `β` lie in the complement of `I`. For every continuous cutoff `φ` near `β` the average
`∫ φ w • Y w` is a limit of exterior operators for `I` between the codes. -/
private theorem isExteriorLimit_of_cutoff {D : MovingVacuumData A R}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (E : MovingSectorData D π)
    (hm : 18 ≤ D.m) (hq : D.q = D.m) (hξ : ∀ i, D.ξ i = (i.val : ℝ) / D.m)
    {u : unitary (H →L[ℂ] H)} {Y : UnitAddCircle → H ≃ₗᵢ[ℂ] K}
    (hYc : ∀ ζ, Continuous fun w ↦ Y w ζ)
    (hY : ∀ w ζ, E.J ((E.rot (-w) : K →L[ℂ] K) (Y w ζ)) =
      HilbertTensorPow.place 0 (u : H →L[ℂ] H)
        (D.J ((D.rotation.onCircle (-w) : H →L[ℂ] H) ζ)))
    {n g : ℕ → ℕ} [∀ k, NeZero (n k)] (hn : Tendsto n atTop atTop)
    (hg : ∀ k, 0 < g k ∧ 64 * D.q * 4 ^ k ∣ n k * g k) {J : Type*} (b : HilbertBasis J ℂ H)
    {𝒟 : ℕ → Type*} [∀ k, NormedAddCommGroup (𝒟 k)] [∀ k, InnerProductSpace ℂ (𝒟 k)]
    [∀ k, CompleteSpace (𝒟 k)]
    (B : ∀ k, HilbertBasis (ZMod (n k) → CutLetter (Fin (cutCount D.m k)) (g k) J) ℂ (𝒟 k))
    {I : ProperArc} {β : ℝ} (hβ : ∀ t, |t - β| ≤ 13 / (2 * D.m) → circleTurnPoint t ∈ I.compl)
    {φ : UnitAddCircle → ℝ} (hφ : Continuous φ) (h₀ : ∀ w, 0 ≤ φ w) (h₁ : ∀ w, φ w ≤ 1)
    (hφβ : ∀ w, φ w ≠ 0 → ‖w - (β : UnitAddCircle)‖ < 1 / (10 * D.m)) {W : H →L[ℂ] K}
    (hW : ∀ ζ, W ζ = ∫ w, (φ w : ℂ) • Y w ζ) :
    IsExteriorLimit B (fun k ↦ D.cutCode k b (B k)) (fun k ↦ E.cutCode k b (B k)) I W := by
  obtain ⟨k₀, hk₀⟩ :=
    eventually_atTop.1 (hn.eventually (D.eventually_exists_readable_run hm hq hξ hβ))
  -- At every late stage there is a contraction on a run of bins.
  have hO (k : ℕ) : ∃ O : 𝒟 k →L[ℂ] 𝒟 k, ‖O‖ ≤ 1 ∧ (k₀ ≤ k →
      (∃ (j : ZMod (n k)) (r : ℕ) (hr : 0 < r) (hrn : r < n k),
        (cellArc (n k) r j hr hrn).CompactlyInside I.compl ∧
          IsBinSupportedOn (B k) (cyclicArc (n k) r j : Set (ZMod (n k))) O) ∧
      ∀ ζ η, ⟪E.cutCode k b (B k) η, O (D.cutCode k b (B k) ζ)⟫_ℂ =
        ∑ x : Fin (cutCount D.m k) → ZMod (n k) × Fin (g k), ((√(n k * g k) ^ cutCount D.m k)⁻¹ *
          cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i))) ^ 2 •
            ⟪η, (φ (gridPoint (x 0)) : ℂ) • Y (gridPoint (x 0)) ζ⟫_ℂ) := by
    by_cases hk : k₀ ≤ k
    · obtain ⟨j, r, hr, hrn, hrun, hread⟩ := hk₀ k hk
      obtain ⟨O, hO₁, hO₂, hO₃⟩ := E.exists_exterior_operator (Y := fun w ↦ Y w) hY k b (B k) h₀ h₁
        (S := (cyclicArc (n k) r j : Set (ZMod (n k)))) fun x hx hφx ↦ hread x hx (hφβ _ hφx)
      refine ⟨O, hO₁, fun _ ↦ ⟨⟨j, r, hr, hrn, hrun, hO₂⟩, fun ζ η ↦ ?_⟩⟩
      exact E.inner_cutCode_apply b (B k) (Z := fun w ζ ↦ (φ w : ℂ) • Y w ζ)
        (fun x hx ζ ↦ by rw [hO₃ x hx, map_smul, map_smul]) ζ η
    · exact ⟨0, by simp, fun h ↦ absurd h hk⟩
  choose O hO₁ hO₂ using hO
  refine ⟨O, hO₁, eventually_atTop.2 ⟨k₀, fun k hk ↦ (hO₂ k hk).1⟩, fun ζ η ↦ ?_⟩
  -- The matrix elements are averages for the law of the cuts.
  have hc : Continuous fun w ↦ (φ w : ℂ) • Y w ζ :=
    (Complex.continuous_ofReal.comp hφ).smul (hYc ζ)
  have hint := hc.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  rw [hW, ← integral_inner hint]
  refine (tendsto_sum_cutLaw_sq_smul D.ξ D.q_pos hn hg (continuous_const.inner hc)).congr' ?_
  exact eventually_atTop.2 ⟨k₀, fun k hk ↦ ((hO₂ k hk).2 ζ η).symm⟩

/-- **The explicit code of a sector has the exterior comparison with the code of the vacuum.** Let
data of a moving vacuum have `m ≥ 18` equidistant reference cuts and the parameter `q = m`. Let the
reference isometry of a sector be that of the vacuum with a unitary `u` in slot `0`, up to a unitary
`V` that intertwines the observables of the arcs off the first reference cell. Then on `8 * 2 ^ k`
bins the codes over the cuts have the exterior comparison up to every `ℓ` with `ℓ + 13 / m < 1`.
`module: sector-exterior-comparison.codes` -/
theorem hasExteriorComparison {D : MovingVacuumData A R}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (E : MovingSectorData D π)
    (hm : 18 ≤ D.m) (hq : D.q = D.m) (hξ : ∀ i, D.ξ i = (i.val : ℝ) / D.m)
    {u : unitary (H →L[ℂ] H)} {V : K ≃ₗᵢ[ℂ] H}
    (hJ : ∀ ξ, E.J ξ = HilbertTensorPow.place 0 (u : H →L[ℂ] H) (D.J (V ξ)))
    (hV : ∀ I : ProperArc, (∀ t, 0 < t → t < nextCut D.ξ 0 → circleTurnPoint t ∉ I) →
      ∀ a ∈ A.algebras I, ∀ ξ, V (π I a ξ) = a (V ξ))
    {n g : ℕ → ℕ} [∀ k, NeZero (n k)] (hn : ∀ k, n k = 8 * 2 ^ k)
    (hg : ∀ k, 0 < g k ∧ 64 * D.q * 4 ^ k ∣ n k * g k) {J : Type*} (b : HilbertBasis J ℂ H)
    {𝒟 : ℕ → Type*} [∀ k, NormedAddCommGroup (𝒟 k)] [∀ k, InnerProductSpace ℂ (𝒟 k)]
    [∀ k, CompleteSpace (𝒟 k)]
    (B : ∀ k, HilbertBasis (ZMod (n k) → CutLetter (Fin (cutCount D.m k)) (g k) J) ℂ (𝒟 k))
    {ℓ : ℝ} (hℓ : ℓ + 13 / D.m < 1) :
    A.HasExteriorComparison π B (fun k ↦ D.cutCode k b (B k)) (fun k ↦ E.cutCode k b (B k)) ℓ := by
  intro I hI
  have hm₀ : (18 : ℝ) ≤ D.m := by exact_mod_cast hm
  have hm₁ : (0 : ℝ) < D.m := by linarith
  obtain ⟨β, hβ⟩ := hI.exists_middle (δ := 13 / (2 * D.m))
    (by rw [show 2 * (13 / (2 * (D.m : ℝ))) = 13 / D.m by field_simp]; exact hℓ.le)
  obtain ⟨Y, hYc, hYJ, hYI⟩ := E.exists_transfer hJ hV
  have hn' : Tendsto n atTop atTop := by
    rw [show n = fun k ↦ 8 * 2 ^ k from funext hn]
    exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop' (by norm_num)
  -- Near `β` the first reference cell, moved to the cut `0`, misses `I`.
  have hYβ (w : UnitAddCircle) (hw : ‖w - (β : UnitAddCircle)‖ < 1 / (10 * D.m)) (a)
      (ha : a ∈ A.algebras I) (ζ) : π I a (Y w ζ) = Y w (a ζ) := by
    obtain ⟨d, hd, hdβ⟩ := UnitAddCircle.exists_lift_abs_eq (w - (β : UnitAddCircle))
    obtain rfl : ((β + d : ℝ) : UnitAddCircle) = w := by
      rw [AddCircle.coe_add, hd, add_sub_cancel]
    refine hYI I _ (fun t ht₀ ht₁ hmem ↦ ?_) a ha ζ
    have hgap := nextCut_equidistant (0 : Fin D.m)
    rw [← funext hξ, ← hξ, D.ξ_zero, sub_zero] at hgap
    refine Set.disjoint_left.1 I.disjoint_compl hmem (hβ _ ?_)
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (hdβ.trans_lt hw)
    have h₃ : 1 / (D.m : ℝ) + 1 / (10 * D.m) ≤ 13 / (2 * D.m) := by
      rw [← sub_nonneg]
      have : 13 / (2 * (D.m : ℝ)) - (1 / D.m + 1 / (10 * D.m)) = 27 / (5 * D.m) := by
        field_simp; norm_num
      rw [this]; positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- The average of the unitaries with a cutoff near `β` is a limit of exterior operators.
  refine LinearIsometryEquiv.dense_of_integral_smul_mem (μ := (volume : Measure UnitAddCircle)) hYc
    (β : UnitAddCircle) (δ₀ := 1 / (10 * D.m)) (by positivity) fun φ hφ h₀ h₁ hφβ ζ ↦ ?_
  simp only [dist_eq_norm] at hφβ
  have hφ' : Continuous fun w ↦ (φ w : ℂ) := Complex.continuous_ofReal.comp hφ
  obtain ⟨W, hW⟩ := ContinuousLinearMap.exists_integral_smul (μ := (volume : Measure UnitAddCircle))
    (c := fun w ↦ (Y w : H →L[ℂ] K)) (M := 1)
    (hφ'.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun ζ ↦ (hYc ζ).aestronglyMeasurable) (fun w ζ ↦ by simp)
  replace hW : ∀ ζ, W ζ = ∫ w, (φ w : ℂ) • Y w ζ := hW
  refine Submodule.subset_span ⟨W, ζ, isExteriorLimit_of_cutoff E hm hq hξ hYc hYJ hn' hg b B hβ
    hφ h₀ h₁ hφβ hW, fun a ha ↦ ?_, hW ζ⟩
  ext ζ
  have hint : Integrable (fun w ↦ (φ w : ℂ) • Y w ζ) volume :=
    (hφ'.smul (hYc ζ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hW, hW,
    ← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  by_cases hw : φ w = 0
  · simp [hw]
  · simp only [map_smul]
    exact congrArg _ (hYβ w (hφβ w hw) a ha ζ)

end CftAnyons.MovingSectorData
