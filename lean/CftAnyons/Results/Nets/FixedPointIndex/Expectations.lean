/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex
import CftAnyons.Results.Nets.FixedPointIndex.Restriction
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Two constructions of expectations

The average over finitely many isometries that commute with the smaller algebra is a normal
conditional expectation if it has values there. An expectation between algebras on `H` that are
normalised by a finite group restricts to the algebras of the restrictions of their fixed points to
the space of the fixed vectors. Both constructions keep a Pimsner-Popa inequality.
-/

@[expose] public section

open ContinuousLinearMap Set

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}

/-- The average over isometries `V i` that commute with `N`: if it maps `M` into `N` and one of the
isometries satisfies `V† x V = x` on `M`, then `N ⊆ M` has finite index.
A step in the proof of `module: fixed-point-index.main`. -/
theorem hasFiniteIndex_of_isometries {N M : VonNeumannAlgebra K} (h : N ≤ M) {ι : Type*} [Fintype ι]
    {V : ι → K →L[ℂ] K} (hV : ∀ i, star (V i) * V i = 1) (hN : ∀ i, ∀ b ∈ N, V i * b = b * V i)
    (i₀ : ι) (h₀ : ∀ x ∈ M, star (V i₀) * x * V i₀ = x)
    (hE : ∀ x ∈ M, ((Fintype.card ι : ℝ)⁻¹ : ℂ) • ∑ i, star (V i) * x * V i ∈ N) :
    HasFiniteIndex N M := by
  have : Nonempty ι := ⟨i₀⟩
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hreal (x : K →L[ℂ] K) : ((Fintype.card ι : ℝ)⁻¹ : ℂ) • x = (Fintype.card ι : ℝ)⁻¹ • x := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; simp
  have hN' (i : ι) (b : K →L[ℂ] K) (hb : b ∈ N) : star (V i) * b = b * star (V i) := by
    simpa using (congrArg star (hN i (star b) (star_mem hb))).symm
  have hpos (x : K →L[ℂ] K) (hx : 0 ≤ x) (i : ι) : 0 ≤ star (V i) * x * V i :=
    star_left_conjugate_nonneg hx _
  refine ⟨fun x ↦ ((Fintype.card ι : ℝ)⁻¹ : ℂ) • ∑ i, star (V i) * x * V i,
    ⟨h, hE, fun x _ y _ ↦ ?_, fun z x _ ↦ ?_, fun x _ ↦ ?_, fun x _ hx ↦ ?_, fun b hb ↦ ?_,
      fun b hb x _ d hd ↦ ?_, fun r ↦ Continuous.continuousOn ?_⟩, _, inv_pos.2 hcard,
    fun x hx hx₀ ↦ ?_⟩
  · simp only [mul_add, add_mul, Finset.sum_add_distrib, smul_add]
  · simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
    rw [smul_comm]
  · simp [mul_assoc]
  · rw [hreal]
    exact smul_nonneg (inv_nonneg.2 hcard.le) (Finset.sum_nonneg fun i _ ↦ hpos x hx i)
  · have hi (i : ι) : star (V i) * b * V i = b := by rw [hN' i b hb, mul_assoc, hV, mul_one]
    simp only [hi, Finset.sum_const, Finset.card_univ]
    rw [hreal, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard.ne', one_smul]
  · have hi (i : ι) : star (V i) * (b * x * d) * V i = b * (star (V i) * x * V i) * d := by
      calc star (V i) * (b * x * d) * V i = (star (V i) * b) * x * (d * V i) := by
            simp only [mul_assoc]
        _ = _ := by rw [hN' i b hb, ← hN i d hd]; simp only [mul_assoc]
    simp only [hi, ← Finset.mul_sum, ← Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  · refine PointwiseConvergenceCLM.continuous_of_continuous_eval fun ξ ↦ ?_
    have hc (η : K) : Continuous fun X : K →Lₚₜ[ℂ] K ↦ X η := continuous_eval_const η
    have : Continuous fun X : K →Lₚₜ[ℂ] K ↦
        ((Fintype.card ι : ℝ)⁻¹ : ℂ) • ∑ i, star (V i) (X (V i ξ)) :=
      (continuous_finsetSum _ fun i _ ↦ (star (V i)).continuous.comp (hc (V i ξ))).const_smul _
    convert this using 2 with X
    change (((Fintype.card ι : ℝ)⁻¹ : ℂ) • ∑ i, star (V i) * (show K →L[ℂ] K from X) * V i) ξ = _
    simp only [smul_apply, sum_apply]
    rfl
  · beta_reduce
    rw [hreal]
    refine smul_le_smul_of_nonneg_left ?_ (inv_nonneg.2 hcard.le)
    calc x = star (V i₀) * x * V i₀ := (h₀ x hx).symm
      _ ≤ _ := Finset.single_le_sum (f := fun i ↦ star (V i) * x * V i)
        (fun i _ ↦ hpos x hx₀ i) (Finset.mem_univ i₀)

/-- An expectation of `D` onto `N` that satisfies the Pimsner-Popa inequality restricts to the
algebras `N'` and `D'` of the restrictions of the fixed points, if an isometry `S : H → K` absorbs
the fixed points of `D`. The expectation is `T ↦ j† E(S† T S) j`.
A step in the proof of `module: fixed-point-index.main`. -/
theorem HasFiniteIndex.restrict [Finite G] {N D : VonNeumannAlgebra H}
    {N' D' : VonNeumannAlgebra K}
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ})
    (hG : ∀ u ∈ G, ∀ a ∈ N, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ N)
    (hN' : ∀ T, T ∈ N' ↔ ∃ a ∈ N, (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = a (j ξ))
    (hD' : ∀ T, T ∈ D' ↔ ∃ a ∈ D, (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = a (j ξ))
    {S : H →ₗᵢ[ℂ] K} (hS : ∀ b ∈ D, (∀ u ∈ G, Commute b (u : H →L[ℂ] H)) →
      ∀ ξ, j (S (b ξ)) = b (j (S ξ)))
    (hi : HasFiniteIndex N D) : HasFiniteIndex N' D' := by
  let := Fintype.ofFinite G
  obtain ⟨E, hE, c, hc, hcE⟩ := hi
  set J := j.toContinuousLinearMap
  set V := S.toContinuousLinearMap
  have hVV : adjoint V ∘L V = 1 := S.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp
    S.norm_map
  -- `T S = S a` and `S† T S = a` for the restriction `T` of `a`
  have hTV {T : K →L[ℂ] K} {a : H →L[ℂ] H} (ha : a ∈ D) (haG : ∀ u ∈ G, Commute a (u : H →L[ℂ] H))
      (h : ∀ ξ, j (T ξ) = a (j ξ)) : T ∘L V = V ∘L a :=
    ContinuousLinearMap.ext fun ξ ↦ j.injective ((h (S ξ)).trans (hS a ha haG ξ).symm)
  have hVTV {T : K →L[ℂ] K} {a : H →L[ℂ] H} (h : T ∘L V = V ∘L a) :
      adjoint V ∘L T ∘L V = a := by
    rw [h, ← comp_assoc, hVV]; exact one_mul a
  have hmem {T : K →L[ℂ] K} (hT : T ∈ D') : adjoint V ∘L T ∘L V ∈ D := by
    obtain ⟨a, ha, haG, h⟩ := (hD' T).1 hT
    rwa [hVTV (hTV ha haG h)]
  have hJJ {T : K →L[ℂ] K} {a : H →L[ℂ] H} (h : ∀ ξ, j (T ξ) = a (j ξ)) : a ∘L J = J ∘L T :=
    ContinuousLinearMap.ext fun ξ ↦ (h ξ).symm
  have hbi {b d T : K →L[ℂ] K} (hb : b ∈ N') (hT : T ∈ D') (hd : d ∈ N') :
      adjoint J ∘L E (adjoint V ∘L (b * T * d) ∘L V) ∘L J =
        b * (adjoint J ∘L E (adjoint V ∘L T ∘L V) ∘L J) * d := by
    obtain ⟨x, hx, hxG, hbx⟩ := (hN' b).1 hb
    obtain ⟨a, ha, haG, hTa⟩ := (hD' T).1 hT
    obtain ⟨y, hy, hyG, hdy⟩ := (hN' d).1 hd
    have h₁ := hTV (hE.le hx) hxG hbx
    have h₂ := hTV ha haG hTa
    have h₃ := hTV (hE.le hy) hyG hdy
    have h : (b * T * d) ∘L V = V ∘L (x * a * y) := by
      calc (b * T * d) ∘L V = b ∘L T ∘L (d ∘L V) := rfl
        _ = b ∘L (T ∘L V) ∘L y := by rw [h₃]; rfl
        _ = (b ∘L V) ∘L a ∘L y := by rw [h₂]; rfl
        _ = _ := by rw [h₁]; rfl
    rw [hVTV h, hVTV h₂, hE.bimodule x hx a ha y hy]
    calc adjoint J ∘L (x * E a * y) ∘L J = (adjoint J ∘L x) ∘L E a ∘L (y ∘L J) := rfl
      _ = _ := by rw [adjoint_comp_eq hj hxG hbx, hJJ hdy]; rfl
  have hpos {T : K →L[ℂ] K} (hT : 0 ≤ T) : 0 ≤ adjoint V ∘L T ∘L V :=
    nonneg_iff_isPositive.2 ((nonneg_iff_isPositive.1 hT).adjoint_conj V)
  have hpos' {a : H →L[ℂ] H} (ha : 0 ≤ a) : 0 ≤ adjoint J ∘L a ∘L J :=
    nonneg_iff_isPositive.2 ((nonneg_iff_isPositive.1 ha).adjoint_conj J)
  have hfix {T : K →L[ℂ] K} (hT : T ∈ D') : adjoint J ∘L (adjoint V ∘L T ∘L V) ∘L J = T := by
    obtain ⟨a, ha, haG, h⟩ := (hD' T).1 hT
    rw [hVTV (hTV ha haG h), ← eq_compress_of_intertwines h]
  have hle : N' ≤ D' := fun T hT ↦ by
    obtain ⟨a, ha, haG, h⟩ := (hN' T).1 hT
    exact (hD' T).2 ⟨a, hE.le ha, haG, h⟩
  refine ⟨fun T ↦ adjoint J ∘L E (adjoint V ∘L T ∘L V) ∘L J,
    ⟨hle, fun T hT ↦ ?_, fun x hx y hy ↦ ?_, fun z x hx ↦ ?_, fun x hx ↦ ?_,
      fun x hx hx₀ ↦ hpos' (hE.nonneg _ (hmem hx) (hpos hx₀)), fun T hT ↦ ?_,
      fun b hb x hx d hd ↦ hbi hb hx hd, ?_⟩, c, hc, fun x hx hx₀ ↦ ?_⟩
  · -- the compression of `n = E a` is the restriction of the average of `n` over `G`
    have hn := hE.mem _ (hmem hT)
    set n := E (adjoint V ∘L T ∘L V)
    have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    let n' := (Fintype.card G : ℂ)⁻¹ • ∑ v : G, (v.1 : H →L[ℂ] H) * n * star (v.1 : H →L[ℂ] H)
    have hn' : ∀ u ∈ G, Commute n' (u : H →L[ℂ] H) := fun u hu ↦
      (commute_sum_conj n u hu).smul_left _
    have he : adjoint J ∘L n' ∘L J = adjoint J ∘L n ∘L J := by
      simp only [n', smul_comp, comp_smul, finsetSum_comp, comp_finsetSum]
      rw [Finset.sum_congr rfl fun v _ ↦ compress_conj hj n v.2, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
    exact (hN' _).2 ⟨n', N.smul_mem (sum_mem fun v _ ↦ hG v.1 v.2 n hn) _, hn', fun ξ ↦ by
      rw [← he]; exact intertwines_compress hj hn' ξ⟩
  · simp only [add_comp, comp_add]
    rw [hE.map_add _ (hmem hx) _ (hmem hy), add_comp, comp_add]
  · simp only [smul_comp, comp_smul]
    rw [hE.map_smul z _ (hmem hx), smul_comp, comp_smul]
  · have h : adjoint V ∘L star x ∘L V = star (adjoint V ∘L x ∘L V) := by
      simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]
    simp only [h]
    rw [hE.map_star _ (hmem hx)]
    simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]
  · obtain ⟨a, ha, haG, h⟩ := (hN' T).1 hT
    have h' := hfix (hle hT)
    rw [hVTV (hTV (hE.le ha) haG h)] at h' ⊢
    rwa [hE.of_mem a ha]
  · refine IsNormalOn.comp_clm (hE.normal.comp ((IsNormalOn.id _).comp_clm (adjoint V) V)
      fun r ↦ ⟨‖adjoint V‖ * (r * ‖V‖), fun T hT hr ↦ ⟨hmem hT, ?_⟩⟩) (adjoint J) J
    refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  · have h := hpos' (sub_nonneg.2 (hcE _ (hmem hx) (hpos hx₀)))
    rw [sub_comp, comp_sub, sub_nonneg, smul_comp, comp_smul, hfix hx] at h
    exact h

end CftAnyons
