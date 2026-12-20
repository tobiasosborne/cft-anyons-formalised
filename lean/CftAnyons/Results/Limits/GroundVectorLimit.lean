/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EnergyBand
public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.ForMathlib.IndicatorCfc
public import CftAnyons.ForMathlib.LoewnerForm
public import CftAnyons.Results.Limits.HeatBands
public import CftAnyons.Results.Limits.HeatFunctions

/-! # The ground vectors of a heat limit converge after phases

Let the largest eigenvalue `ν` of the limit heat of a heat limit be simple, with unit eigenvector
`Ω`. A heat of finite extended trace norm has finitely many spectral points above a positive
threshold, so `ν` is isolated, and the energy band at some threshold `0 < s < ν` is the projection
onto the line of `Ω` (`exists_energyBand_eq_inner_smul`). The bands of the stages converge in norm.
So the largest eigenvalues of the stages converge to `ν` and their unit eigenvectors converge to
`Ω` in the common space after a choice of phases (`HeatLimit.tendsto_ground`), their vector states
converge uniformly on bounded sets (`HeatLimit.tendsto_ground_expectation`), and eventually the
largest eigenvalues of the stages are simple with a uniform gap
(`HeatLimit.eventually_ground_unique`).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

section Band

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem re_inner_le_of_le_smul_one {Q : H →L[ℂ] H} {c : ℝ}
    (h : Q ≤ c • (1 : H →L[ℂ] H)) (x : H) : (⟪x, Q x⟫_ℂ).re ≤ c * ‖x‖ ^ 2 := by
  have h1 := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, map_sub,
    ContinuousLinearMap.re_inner_real_smul_one_apply] at h1
  exact sub_nonneg.mp h1

private theorem re_inner_apply_of_eq_smul {Q : H →L[ℂ] H} {y : ℝ} {x : H}
    (h : Q x = (y : ℂ) • x) : (⟪x, Q x⟫_ℂ).re = y * ‖x‖ ^ 2 := by
  rw [h, inner_smul_right, Complex.re_ofReal_mul]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x

variable [CompleteSpace H]

/-- Below the threshold the form of `Q` is at most `s`. -/
private theorem re_inner_le_of_energyBand_eq_zero {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) {s : ℝ}
    (hs : 0 ≤ s)
    (hχ : ContinuousOn (Set.indicator (Set.Ici s) (1 : ℝ → ℝ)) (spectrum ℝ Q)) {ξ : H}
    (hξ : energyBand Q s ξ = 0) : (⟪ξ, Q ξ⟫_ℂ).re ≤ s * ‖ξ‖ ^ 2 := by
  have hn : ‖Q ∘L (1 - energyBand Q s)‖ ≤ s := by
    rw [comp_one_sub_energyBand_eq_cfc h0 hχ]
    refine norm_cfc_le hs fun x hx ↦ ?_
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h0 hx
    by_cases hxs : x ∈ Set.Ici s
    · simpa [hxs] using hs
    · simpa [hxs, abs_of_nonneg hx0] using (not_le.mp hxs).le
  have hQ : Q ξ = (Q ∘L (1 - energyBand Q s)) ξ := by simp [hξ]
  calc (⟪ξ, Q ξ⟫_ℂ).re ≤ ‖⟪ξ, Q ξ⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖ξ‖ * ‖Q ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (s * ‖ξ‖) := by
        rw [hQ]
        gcongr
        exact ContinuousLinearMap.le_of_opNorm_le _ hn ξ
    _ = s * ‖ξ‖ ^ 2 := by ring

/-- The band fixes the eigenvectors with eigenvalue above the threshold. -/
private theorem energyBand_apply_of_eq_smul {Q : H →L[ℂ] H} (h0 : 0 ≤ Q) {s : ℝ}
    (hs : 0 ≤ s)
    (hχ : ContinuousOn (Set.indicator (Set.Ici s) (1 : ℝ → ℝ)) (spectrum ℝ Q)) {y : ℝ}
    (hy : s < y) {ξ : H} (hξ : Q ξ = (y : ℂ) • ξ) : energyBand Q s ξ = ξ := by
  have hidem : energyBand Q s (energyBand Q s ξ) = energyBand Q s ξ :=
    DFunLike.congr_fun (isStarProjection_cfc_indicator_Ici Q s).isIdempotentElem ξ
  have hcomm : Q (energyBand Q s ξ) = energyBand Q s (Q ξ) := by
    have h := (cfc_commute_cfc id (Set.indicator (Set.Ici s) (1 : ℝ → ℝ)) Q).eq
    rw [cfc_id ℝ Q (IsSelfAdjoint.of_nonneg h0)] at h
    exact DFunLike.congr_fun h ξ
  have h1 := re_inner_le_of_energyBand_eq_zero h0 hs hχ (ξ := ξ - energyBand Q s ξ)
    (by rw [map_sub, hidem, sub_self])
  rw [re_inner_apply_of_eq_smul (y := y) (by rw [map_sub, hcomm, hξ, map_smul, smul_sub])] at h1
  have h2 : ‖ξ - energyBand Q s ξ‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖ξ - energyBand Q s ξ‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm h2 (sq_nonneg _))))).symm

/-- A projection onto the line of a unit vector. -/
private theorem apply_eq_inner_smul_of_isStarProjection {E : H →L[ℂ] H}
    (hE : IsStarProjection E) {u : H} (hu : ‖u‖ = 1) (hEu : E u = u)
    (h : ∀ ξ, ∃ c : ℂ, E ξ = c • u) (ξ : H) : E ξ = ⟪u, ξ⟫_ℂ • u := by
  obtain ⟨c, hc⟩ := h ξ
  have h1 : ⟪u, E ξ⟫_ℂ = ⟪u, ξ⟫_ℂ := by
    have := hE.isSelfAdjoint.isSymmetric u ξ
    simp only [ContinuousLinearMap.coe_coe, hEu] at this
    exact this.symm
  rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hu] at h1
  rw [hc, ← h1]
  simp

/-- A simple largest eigenvalue `ν > 0` of a positive contraction of finite extended trace norm is
isolated: there is a threshold `0 < s < ν` outside the spectrum at which the energy band is the
projection onto the line of the eigenvector `Ω`, and the form of `X` is at most `s` on the
complement of `Ω`. `module: ground-vector-limit.isolated` -/
theorem exists_energyBand_eq_inner_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hT : extendedTraceNorm X ≠ ⊤) (ν : ℝ) (hν0 : 0 < ν) (hν : X ≤ ν • (1 : H →L[ℂ] H))
    (Ω : H) (hΩ : ‖Ω‖ = 1) (hX : X Ω = (ν : ℂ) • Ω)
    (hsimple : ∀ ξ, X ξ = (ν : ℂ) • ξ → ∃ c : ℂ, ξ = c • Ω) :
    ∃ s : ℝ, 0 < s ∧ s < ν ∧ s ∉ spectrum ℝ X ∧ (∀ ξ, energyBand X s ξ = ⟪Ω, ξ⟫_ℂ • Ω) ∧
      ∀ ξ, ⟪Ω, ξ⟫_ℂ = 0 → (⟪ξ, X ξ⟫_ℂ).re ≤ s * ‖ξ‖ ^ 2 := by
  have hfin := (finite_spectrum_of_extendedTraceNorm X h0 h1 hT (ν / 2) (half_pos hν0)).1
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image
    (insert (ν / 2) ((spectrum ℝ X ∩ Set.Ici (ν / 2)) ∩ Set.Iio ν)) id
    ((hfin.inter_of_left _).insert _) (Set.insert_nonempty _ _)
  have hm1 : ν / 2 ≤ m := hmax _ (Set.mem_insert _ _)
  have hm2 : m < ν := by
    rcases hm with rfl | hm
    · exact half_lt_self hν0
    · exact hm.2
  obtain ⟨s, hms, hsν⟩ := exists_between hm2
  have hs0 : 0 < s := by linarith
  have hgap : ∀ x ∈ spectrum ℝ X, s ≤ x → ν ≤ x := fun x hx hsx ↦ by
    by_contra hxν
    have : x ≤ m := hmax x (Set.mem_insert_of_mem _
      ⟨⟨hx, Set.mem_Ici.mpr (by linarith)⟩, not_le.mp hxν⟩)
    linarith
  have hreg : s ∉ spectrum ℝ X := fun h ↦ absurd (hgap s h le_rfl) (not_le.mpr hsν)
  have hχ := continuousOn_indicator_Ici_of_notMem hreg
  have hle : ∀ x ∈ spectrum ℝ X, x ≤ ν := by
    rw [← Algebra.algebraMap_eq_smul_one] at hν
    exact (le_algebraMap_iff_spectrum_le (IsSelfAdjoint.of_nonneg h0)).mp hν
  have hXE : X ∘L energyBand X s = ν • energyBand X s := by
    rw [comp_energyBand_eq_cfc h0 hχ, energyBand, ← cfc_const_mul ν _ X hχ]
    refine cfc_congr fun x hx ↦ ?_
    by_cases hxs : x ∈ Set.Ici s
    · simp [le_antisymm (hle x hx) (hgap x hx hxs)]
    · simp [hxs]
  have hband : ∀ ξ, energyBand X s ξ = ⟪Ω, ξ⟫_ℂ • Ω :=
    apply_eq_inner_smul_of_isStarProjection (isStarProjection_cfc_indicator_Ici X s) hΩ
      (energyBand_apply_of_eq_smul h0 hs0.le hχ hsν hX)
      fun ξ ↦ hsimple _ (DFunLike.congr_fun hXE ξ)
  exact ⟨s, hs0, hsν, hreg, hband, fun ξ hξ ↦
    re_inner_le_of_energyBand_eq_zero h0 hs0.le hχ (by rw [hband, hξ, zero_smul])⟩

end Band

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- An eigenvalue of the limit heat is positive, because the limit heat is injective. -/
private theorem HeatLimit.eigenvalue_pos (P : HeatLimit l K G 𝓗) {ν : ℝ} {Ω : 𝓗} (hΩ : ‖Ω‖ = 1)
    (hX : P.limitHeat Ω = (ν : ℂ) • Ω) : 0 < ν := by
  have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    P.limitHeat_nonneg).re_inner_nonneg_right Ω
  have h2 := re_inner_apply_of_eq_smul hX
  rw [hΩ, one_pow, mul_one] at h2
  refine lt_of_le_of_ne (h2 ▸ h1) fun h ↦ ?_
  have : Ω = 0 := P.limitHeat_injective (by rw [hX, ← h, map_zero, Complex.ofReal_zero, zero_smul])
  simp [this] at hΩ

/-- For an isometry `V`, the form of `V Q V†` at a unit vector is at most the bound of `Q`. -/
private theorem re_inner_conj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (V : E →ₗᵢ[ℂ] G) {Q : E →L[ℂ] E} {c : ℝ} (hc : 0 ≤ c)
    (h : Q ≤ c • (1 : E →L[ℂ] E)) {v : G} (hv : ‖v‖ = 1) :
    (⟪v, (V.toContinuousLinearMap ∘L Q ∘L
      ContinuousLinearMap.adjoint V.toContinuousLinearMap) v⟫_ℂ).re ≤ c := by
  set ψ := ContinuousLinearMap.adjoint V.toContinuousLinearMap v with hψ
  have hψ1 : ‖ψ‖ ≤ 1 := by
    have := (ContinuousLinearMap.adjoint V.toContinuousLinearMap).le_of_opNorm_le
      ((LinearIsometryEquiv.norm_map _ _).trans_le V.norm_toContinuousLinearMap_le) v
    simpa [hv] using this
  have h1 : ⟪v, (V.toContinuousLinearMap ∘L Q ∘L
      ContinuousLinearMap.adjoint V.toContinuousLinearMap) v⟫_ℂ = ⟪ψ, Q ψ⟫_ℂ := by
    rw [hψ, ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [h1]
  calc (⟪ψ, Q ψ⟫_ℂ).re ≤ c * ‖ψ‖ ^ 2 := re_inner_le_of_le_smul_one h ψ
    _ ≤ c * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hψ1
    _ = c := mul_one c

/-- For an isometry `V`, the operator `V Q V†` acts on the range of `V` as `Q`. -/
private theorem conj_apply_map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (V : E →ₗᵢ[ℂ] G) (Q : E →L[ℂ] E) (x : E) :
    (V.toContinuousLinearMap ∘L Q ∘L
      ContinuousLinearMap.adjoint V.toContinuousLinearMap) (V x) = V (Q x) := by
  have h : ContinuousLinearMap.adjoint V.toContinuousLinearMap (V x) = x :=
    DFunLike.congr_fun V.adjoint_comp_self x
  simp [h]

omit [CompleteSpace G] in
private theorem abs_re_inner_sub_le {S T : G →L[ℂ] G} {v : G} (hv : ‖v‖ = 1) :
    |(⟪v, S v⟫_ℂ).re - (⟪v, T v⟫_ℂ).re| ≤ ‖S - T‖ := by
  rw [← Complex.sub_re, ← inner_sub_right, ← sub_apply]
  calc _ ≤ ‖⟪v, (S - T) v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖(S - T) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖S - T‖ := by simpa [hv] using (S - T).le_opNorm v

/-- The largest eigenvalues of the stages converge to the largest eigenvalue of the limit heat. -/
private theorem HeatLimit.tendsto_eigenvalue (P : HeatLimit l K G 𝓗) {ν : ℝ}
    (hν : P.limitHeat ≤ ν • (1 : 𝓗 →L[ℂ] 𝓗)) {Ω : 𝓗} (hΩ : ‖Ω‖ = 1)
    (hX : P.limitHeat Ω = (ν : ℂ) • Ω) {ω : ∀ i, K i} (hω : ∀ i, ‖ω i‖ = 1) {μ : ι → ℝ}
    (hμ : ∀ i, P.heat i ≤ μ i • (1 : K i →L[ℂ] K i))
    (hev : ∀ i, P.heat i (ω i) = (μ i : ℂ) • ω i) : Tendsto μ l (𝓝 ν) := by
  have hlim := tendsto_iff_norm_sub_tendsto_zero.mp P.tendsto_heat_and_trace.1
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ ?_) hlim)
  have hμ0 : 0 ≤ μ i := by
    have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (P.heat_nonneg i)).re_inner_nonneg_right (ω i)
    have h2 := re_inner_apply_of_eq_smul (hev i)
    rw [hω i, one_pow, mul_one] at h2
    exact h2 ▸ h1
  have hJ : ‖P.limitEmb Ω‖ = 1 := by rw [P.limitEmb.norm_map, hΩ]
  have hj : ‖P.emb i (ω i)‖ = 1 := by rw [(P.emb i).norm_map, hω i]
  have a1 := re_inner_conj_le (P.emb i) hμ0 (hμ i) hJ
  have a2 := re_inner_conj_le P.limitEmb (P.eigenvalue_pos hΩ hX).le hν hj
  have b1 := re_inner_apply_of_eq_smul (y := ν) (x := P.limitEmb Ω)
    ((conj_apply_map P.limitEmb P.limitHeat Ω).trans (by rw [hX, map_smul]))
  have b2 := re_inner_apply_of_eq_smul (y := μ i) (x := P.emb i (ω i))
    ((conj_apply_map (P.emb i) (P.heat i) (ω i)).trans (by rw [hev i, map_smul]))
  rw [hJ, one_pow, mul_one] at b1
  rw [hj, one_pow, mul_one] at b2
  have c1 := abs_le.mp (abs_re_inner_sub_le (S := (P.emb i).toContinuousLinearMap ∘L P.heat i ∘L
    ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap)
    (T := P.limitEmb.toContinuousLinearMap ∘L P.limitHeat ∘L
      ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) hJ)
  have c2 := abs_le.mp (abs_re_inner_sub_le (S := (P.emb i).toContinuousLinearMap ∘L P.heat i ∘L
    ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap)
    (T := P.limitEmb.toContinuousLinearMap ∘L P.limitHeat ∘L
      ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) hj)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [c1.1, c2.2]

/-- The common eventual set: at one threshold `0 < s < ν` the band of the limit heat projects onto
the line of `Ω`, the embedded bands of the stages converge to it in norm, and eventually `s < μ i`
and the band of the stage projects onto the line of `ω i`. -/
private theorem HeatLimit.exists_eventually_energyBand (P : HeatLimit l K G 𝓗) {ν : ℝ}
    (hν : P.limitHeat ≤ ν • (1 : 𝓗 →L[ℂ] 𝓗)) {Ω : 𝓗} (hΩ : ‖Ω‖ = 1)
    (hX : P.limitHeat Ω = (ν : ℂ) • Ω)
    (hsimple : ∀ ξ, P.limitHeat ξ = (ν : ℂ) • ξ → ∃ c : ℂ, ξ = c • Ω)
    {ω : ∀ i, K i} (hω : ∀ i, ‖ω i‖ = 1) {μ : ι → ℝ}
    (hμ : ∀ i, P.heat i ≤ μ i • (1 : K i →L[ℂ] K i))
    (hev : ∀ i, P.heat i (ω i) = (μ i : ℂ) • ω i) :
    ∃ s : ℝ, 0 < s ∧ s < ν ∧ (∀ ξ, energyBand P.limitHeat s ξ = ⟪Ω, ξ⟫_ℂ • Ω) ∧
      Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap ∘L energyBand (P.heat i) s ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) l
        (𝓝 (P.limitEmb.toContinuousLinearMap ∘L energyBand P.limitHeat s ∘L
          ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap)) ∧
      ∀ᶠ i in l, s < μ i ∧ ∀ ψ, energyBand (P.heat i) s ψ = ⟪ω i, ψ⟫_ℂ • ω i := by
  obtain ⟨s, hs0, hsν, hreg, hband, -⟩ := exists_energyBand_eq_inner_smul P.limitHeat
    P.limitHeat_nonneg P.limitHeat_le_one P.extendedTraceNorm_limitHeat_ne_top ν
    (P.eigenvalue_pos hΩ hX) hν Ω hΩ hX hsimple
  have hν1 : ν ≤ 1 := by
    have h1 := re_inner_le_of_le_smul_one (c := 1) (by simpa using P.limitHeat_le_one) Ω
    rw [re_inner_apply_of_eq_smul hX, hΩ] at h1
    simpa using h1
  obtain ⟨hlim, hrank⟩ := P.tendsto_energyBand s hs0 (hsν.le.trans hν1) hreg
  refine ⟨s, hs0, hsν, hband, hlim, ?_⟩
  have hΩ0 : Ω ≠ 0 := norm_ne_zero_iff.mp (by simp [hΩ])
  have hone : Module.finrank ℂ (LinearMap.range (energyBand P.limitHeat s : 𝓗 →ₗ[ℂ] 𝓗)) = 1 := by
    have : LinearMap.range (energyBand P.limitHeat s : 𝓗 →ₗ[ℂ] 𝓗) = Submodule.span ℂ {Ω} := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨ξ, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨_, (hband ξ).symm⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨Ω, by simp [hband, inner_self_eq_norm_sq_to_K, hΩ]⟩
    rw [this, finrank_span_singleton hΩ0]
  filter_upwards [(P.tendsto_eigenvalue hν hΩ hX hω hμ hev).eventually_const_lt hsν, hrank]
    with i hi hr
  refine ⟨hi, ?_⟩
  have hfix := energyBand_apply_of_eq_smul (P.heat_nonneg i) hs0.le
    (continuousOn_indicator_heat P i hs0) hi (hev i)
  refine apply_eq_inner_smul_of_isStarProjection (isStarProjection_cfc_indicator_Ici _ s) (hω i)
    hfix fun ψ ↦ ?_
  have hω0 : ω i ≠ 0 := norm_ne_zero_iff.mp (by simp [hω i])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨ω i, ω i, hfix⟩ : LinearMap.range (energyBand (P.heat i) s : K i →ₗ[ℂ] K i))
    (fun h ↦ hω0 congr(($h).1))).mp (hr.trans hone) ⟨_, ψ, rfl⟩
  exact ⟨c, congr(($hc).1).symm⟩

/-- In a heat limit whose limit heat has a simple largest eigenvalue `ν` with unit eigenvector `Ω`,
the largest eigenvalues `μ i` of the stages converge to `ν`, the overlaps of their unit
eigenvectors `ω i` with `Ω` in the common space converge to one in absolute value, and `ω i`
converges to `Ω` there after a choice of phases. `module: ground-vector-limit.ground` -/
theorem HeatLimit.tendsto_ground (P : HeatLimit l K G 𝓗) (ν : ℝ)
    (hν : P.limitHeat ≤ ν • (1 : 𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗) (hΩ : ‖Ω‖ = 1)
    (hX : P.limitHeat Ω = (ν : ℂ) • Ω)
    (hsimple : ∀ ξ, P.limitHeat ξ = (ν : ℂ) • ξ → ∃ c : ℂ, ξ = c • Ω)
    (ω : ∀ i, K i) (hω : ∀ i, ‖ω i‖ = 1) (μ : ι → ℝ)
    (hμ : ∀ i, P.heat i ≤ μ i • (1 : K i →L[ℂ] K i))
    (hev : ∀ i, P.heat i (ω i) = (μ i : ℂ) • ω i) :
    Tendsto μ l (𝓝 ν) ∧ Tendsto (fun i ↦ ‖⟪P.limitEmb Ω, P.emb i (ω i)⟫_ℂ‖) l (𝓝 1) ∧
      ∃ θ : ι → ℂ, (∀ i, ‖θ i‖ = 1) ∧
        Tendsto (fun i ↦ θ i • P.emb i (ω i)) l (𝓝 (P.limitEmb Ω)) := by
  obtain ⟨s, -, -, hband, hlim, hset⟩ :=
    P.exists_eventually_energyBand hν hΩ hX hsimple hω hμ hev
  have he := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  set e : ι → ℝ := fun i ↦ ‖(P.emb i).toContinuousLinearMap ∘L energyBand (P.heat i) s ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
      P.limitEmb.toContinuousLinearMap ∘L energyBand P.limitHeat s ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap‖ with hedef
  set c : ι → ℂ := fun i ↦ ⟪P.limitEmb Ω, P.emb i (ω i)⟫_ℂ with hcdef
  have hJ : ‖P.limitEmb Ω‖ = 1 := by rw [P.limitEmb.norm_map, hΩ]
  have hj (i : ι) : ‖P.emb i (ω i)‖ = 1 := by rw [(P.emb i).norm_map, hω i]
  have hvec : ∀ᶠ i in l, ‖P.emb i (ω i) - c i • P.limitEmb Ω‖ ≤ e i := by
    filter_upwards [hset] with i hi
    have h1 : ((P.emb i).toContinuousLinearMap ∘L energyBand (P.heat i) s ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap) (P.emb i (ω i)) =
        P.emb i (ω i) := by
      rw [conj_apply_map, hi.2, inner_self_eq_norm_sq_to_K, hω i]
      simp
    have h2 : (P.limitEmb.toContinuousLinearMap ∘L energyBand P.limitHeat s ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap) (P.emb i (ω i)) =
        c i • P.limitEmb Ω := by
      simp only [ContinuousLinearMap.comp_apply, hband, ContinuousLinearMap.adjoint_inner_right,
        LinearIsometry.coe_toContinuousLinearMap, map_smul, hcdef]
    have h3 := ((P.emb i).toContinuousLinearMap ∘L energyBand (P.heat i) s ∘L
        ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap -
      P.limitEmb.toContinuousLinearMap ∘L energyBand P.limitHeat s ∘L
        ContinuousLinearMap.adjoint P.limitEmb.toContinuousLinearMap).le_opNorm (P.emb i (ω i))
    rwa [sub_apply, h1, h2, hj i, mul_one] at h3
  have hnorm : ∀ᶠ i in l, ‖‖c i‖ - 1‖ ≤ e i := by
    filter_upwards [hvec] with i hi
    have h := abs_norm_sub_norm_le (P.emb i (ω i)) (c i • P.limitEmb Ω)
    rw [hj i, norm_smul, hJ, mul_one, abs_sub_comm] at h
    exact h.trans hi
  choose θ hθ1 hθ2 using fun i ↦ RCLike.exists_norm_eq_mul_self (c i)
  refine ⟨P.tendsto_eigenvalue hν hΩ hX hω hμ hev, tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hnorm he), θ, hθ1,
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (g := fun i ↦ e i + e i)
      (.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using he.add he))⟩
  filter_upwards [hvec, hnorm] with i h1 h2
  have hsplit : θ i • P.emb i (ω i) - P.limitEmb Ω =
      θ i • (P.emb i (ω i) - c i • P.limitEmb Ω) + ((‖c i‖ - 1 : ℝ) : ℂ) • P.limitEmb Ω := by
    have : ((‖c i‖ - 1 : ℝ) : ℂ) = θ i * c i - 1 := by
      rw [← hθ2 i]
      simp
    rw [this, smul_sub, smul_smul, sub_smul, one_smul]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rwa [norm_smul, hθ1, one_mul]
  · rwa [norm_smul, hJ, mul_one, Complex.norm_real]

/-- In the setting of `HeatLimit.tendsto_ground`, the vector states of the embedded ground vectors
converge to the vector state of `Ω`, uniformly on bounded sets of operators.
`module: ground-vector-limit.states` -/
theorem HeatLimit.tendsto_ground_expectation (P : HeatLimit l K G 𝓗) (ν : ℝ)
    (hν : P.limitHeat ≤ ν • (1 : 𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗) (hΩ : ‖Ω‖ = 1)
    (hX : P.limitHeat Ω = (ν : ℂ) • Ω)
    (hsimple : ∀ ξ, P.limitHeat ξ = (ν : ℂ) • ξ → ∃ c : ℂ, ξ = c • Ω)
    (ω : ∀ i, K i) (hω : ∀ i, ‖ω i‖ = 1) (μ : ι → ℝ)
    (hμ : ∀ i, P.heat i ≤ μ i • (1 : K i →L[ℂ] K i))
    (hev : ∀ i, P.heat i (ω i) = (μ i : ℂ) • ω i) (M : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ A : G →L[ℂ] G, ‖A‖ ≤ M →
      ‖⟪P.emb i (ω i), A (P.emb i (ω i))⟫_ℂ - ⟪P.limitEmb Ω, A (P.limitEmb Ω)⟫_ℂ‖ < ε := by
  intro ε hε
  obtain ⟨-, -, θ, hθ, hlim⟩ := P.tendsto_ground ν hν Ω hΩ hX hsimple ω hω μ hμ hev
  have hM : 0 < 2 * (|M| + 1) := by positivity
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually_lt_const
    (div_pos hε hM)] with i hi A hA
  rw [lt_div_iff₀ hM] at hi
  set w := P.limitEmb Ω with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, P.limitEmb.norm_map, hΩ]
  have hphase : ⟪P.emb i (ω i), A (P.emb i (ω i))⟫_ℂ =
      ⟪θ i • P.emb i (ω i), A (θ i • P.emb i (ω i))⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hθ]
    simp
  set u := θ i • P.emb i (ω i) with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, hθ, (P.emb i).norm_map, hω, one_mul]
  have hAM : ‖A‖ ≤ |M| + 1 := by linarith [le_abs_self M]
  have hdiff : ⟪u, A u⟫_ℂ - ⟪w, A w⟫_ℂ = ⟪u - w, A u⟫_ℂ + ⟪w, A (u - w)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [hphase, hdiff]
  calc _ ≤ ‖u - w‖ * ‖A u‖ + ‖w‖ * ‖A (u - w)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ‖u - w‖ * ((|M| + 1) * ‖u‖) + ‖w‖ * ((|M| + 1) * ‖u - w‖) := by
        gcongr <;> exact A.le_of_opNorm_le hAM _
    _ = ‖u - w‖ * (2 * (|M| + 1)) := by rw [hu1, hw1]; ring
    _ < ε := hi

/-- In the setting of `HeatLimit.tendsto_ground` there is one threshold `0 < s < ν` such that,
eventually, the form of the stage heat is at most `s` on the complement of the ground vector `ω i`,
and the eigenspace of the largest eigenvalue `μ i` is spanned by `ω i`.
`module: ground-vector-limit.unique` -/
theorem HeatLimit.eventually_ground_unique (P : HeatLimit l K G 𝓗) (ν : ℝ)
    (hν : P.limitHeat ≤ ν • (1 : 𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗) (hΩ : ‖Ω‖ = 1)
    (hX : P.limitHeat Ω = (ν : ℂ) • Ω)
    (hsimple : ∀ ξ, P.limitHeat ξ = (ν : ℂ) • ξ → ∃ c : ℂ, ξ = c • Ω)
    (ω : ∀ i, K i) (hω : ∀ i, ‖ω i‖ = 1) (μ : ι → ℝ)
    (hμ : ∀ i, P.heat i ≤ μ i • (1 : K i →L[ℂ] K i))
    (hev : ∀ i, P.heat i (ω i) = (μ i : ℂ) • ω i) :
    ∃ s : ℝ, 0 < s ∧ s < ν ∧ ∀ᶠ i in l,
      (∀ ψ : K i, ⟪ω i, ψ⟫_ℂ = 0 → (⟪ψ, P.heat i ψ⟫_ℂ).re ≤ s * ‖ψ‖ ^ 2) ∧
        ∀ ψ : K i, P.heat i ψ = (μ i : ℂ) • ψ → ∃ c : ℂ, ψ = c • ω i := by
  obtain ⟨s, hs0, hsν, -, -, hset⟩ :=
    P.exists_eventually_energyBand hν hΩ hX hsimple hω hμ hev
  refine ⟨s, hs0, hsν, ?_⟩
  filter_upwards [hset] with i hi
  have hχ := continuousOn_indicator_heat P i hs0
  refine ⟨fun ψ hψ ↦ re_inner_le_of_energyBand_eq_zero (P.heat_nonneg i) hs0.le hχ
    (by rw [hi.2, hψ, zero_smul]), fun ψ hψ ↦ ⟨⟪ω i, ψ⟫_ℂ, ?_⟩⟩
  rw [← hi.2 ψ, energyBand_apply_of_eq_smul (P.heat_nonneg i) hs0.le hχ hi.1 hψ]

end CftAnyons
