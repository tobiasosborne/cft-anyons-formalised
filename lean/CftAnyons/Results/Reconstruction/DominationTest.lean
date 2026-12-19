/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SpectralSubspace
public import CftAnyons.ForMathlib.EffectCompression
public import CftAnyons.ForMathlib.HeatTrace
public import CftAnyons.Results.Reconstruction.DominationInequality

/-! # Vanishing heat domination defect and preparation from one vector -/

@[expose] public section

open Filter ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace CftAnyons

section Pointwise

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

private theorem dominationDefect_antitone (D : StarSubalgebra ℂ (K →L[ℂ] K)) (Ω : K)
    (G : K →L[ℂ] K) : Antitone (dominationDefect D Ω G) := by
  intro L L' hL
  apply dominationDefect_le_of_forall_effect Ω G L' ⟨0, D.zero_mem, le_rfl, zero_le_one⟩
  intro F hFD hF hF'
  exact (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hL ((nonneg_iff_isPositive.mp hF).re_inner_nonneg_right Ω)) _).trans
    (le_dominationDefect_of_effect Ω G L hFD hF hF')

private theorem spectralSubspaceLE_le_span {H : K →L[ℂ] K}
    (hH : H.toLinearMap.IsSymmetric) (E : ℝ) :
    spectralSubspaceLE H E ≤
      Submodule.span ℂ (hH.eigenvectorBasis rfl '' {i | hH.eigenvalues rfl i ≤ E}) := by
  intro x hx
  have hz := (mem_spectralSubspaceLE_iff hH rfl).mp hx
  rw [← (hH.eigenvectorBasis rfl).sum_repr x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rcases le_or_gt (hH.eigenvalues rfl i) E with hi | hi
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · simp [hz i hi]

end Pointwise

variable {K : ℕ → Type*} [∀ N, NormedAddCommGroup (K N)] [∀ N, InnerProductSpace ℂ (K N)]
  [∀ N, FiniteDimensional ℂ (K N)]

-- The heat statement retains the positivity hypotheses in the interface.
set_option linter.unusedVariables false in
/-- Vanishing heat domination defect bounds the heat traces uniformly.
`module: domination-test.heat_bounded` -/
theorem exists_trace_exp_le_of_dominationTest
    (D : ∀ N, StarSubalgebra ℂ (K N →L[ℂ] K N)) (Ω : ∀ N, K N) (hΩ : ∀ N, ‖Ω N‖ = 1)
    (H : ∀ N, K N →L[ℂ] K N) (hH : ∀ N, 0 ≤ H N) (β : ℝ) (hβ : 0 < β)
    (hV : ∀ ε > 0, ∃ L : ℝ, ∀ᶠ N in atTop,
      dominationDefect (D N) (Ω N) (NormedSpace.exp (-β • H N)) L ≤ ε) :
    ∃ Z : ℝ, ∀ N, (LinearMap.trace ℂ (K N) (NormedSpace.exp (-β • H N) :
      K N →L[ℂ] K N)).re ≤ Z := by
  obtain ⟨L, hL⟩ := hV 1 zero_lt_one
  have hb : atTop.IsBoundedUnder (· ≤ ·)
      (fun N ↦ (LinearMap.trace ℂ (K N)
        (NormedSpace.exp (-β • H N) : K N →L[ℂ] K N)).re) := by
    refine ⟨L + 1, ?_⟩
    rw [eventually_map]
    filter_upwards [hL] with N hN
    have h := le_dominationDefect_of_effect (Ω N) (NormedSpace.exp (-β • H N)) L
      (D N).one_mem zero_le_one le_rfl
    have h' := h.trans hN
    simp only [one_def, comp_id, id_apply, inner_self_eq_one_of_norm_eq_one (hΩ N),
      Complex.one_re, mul_one] at h'
    exact sub_le_iff_le_add.mp h' |>.trans_eq (add_comm 1 L)
  simpa only [bddAbove_def, Set.forall_mem_range] using hb.bddAbove_range

-- The preparation statement retains the normalization hypothesis in the interface.
set_option linter.unusedVariables false in
/-- Vanishing heat domination defect gives uniform preparation below each energy cutoff.
`module: domination-test.preparation` -/
theorem exists_preparation_of_dominationTest
    (D : ∀ N, StarSubalgebra ℂ (K N →L[ℂ] K N)) (Ω : ∀ N, K N) (hΩ : ∀ N, ‖Ω N‖ = 1)
    (H : ∀ N, K N →L[ℂ] K N) (hH : ∀ N, 0 ≤ H N) (β : ℝ) (hβ : 0 < β)
    (hV : ∀ ε > 0, ∃ L : ℝ, ∀ᶠ N in atTop,
      dominationDefect (D N) (Ω N) (NormedSpace.exp (-β • H N)) L ≤ ε) (E : ℝ) :
    ∀ ε > 0, ∃ C : ℝ, ∀ᶠ N in atTop, ∀ ξ ∈ spectralSubspaceLE (H N) E, ‖ξ‖ = 1 →
      ∃ A ∈ Set.centralizer (D N : Set (K N →L[ℂ] K N)), ‖A‖ ≤ C ∧ ‖ξ - A (Ω N)‖ ≤ ε := by
  intro ε hε
  let γ := Real.exp (-β * E)
  have hγ : 0 < γ := Real.exp_pos _
  obtain ⟨L₀, hL₀⟩ := hV (γ * ε ^ 2) (by positivity)
  let L := max L₀ 0
  refine ⟨√(L / γ), ?_⟩
  filter_upwards [hL₀] with N hN
  let G := NormedSpace.exp (-β • H N)
  have hdef : dominationDefect (D N) (Ω N) G L ≤ γ * ε ^ 2 :=
    (dominationDefect_antitone (D N) (Ω N) G (le_max_left L₀ 0)).trans hN
  have hsym := (nonneg_iff_isPositive.mp (hH N)).toLinearMap.isSymmetric
  let b := hsym.eigenvectorBasis rfl
  let e := hsym.eigenvalues rfl
  let g (i) := Real.exp (-β * e i)
  have he (i) : H N (b i) = (e i : ℂ) • b i := hsym.apply_eigenvectorBasis rfl i
  obtain ⟨A, hA, hbound⟩ := exists_linear_preparation (D N) (Ω N) b g
    (fun i ↦ (Real.exp_pos _).le) G (fun i ↦ exp_neg_smul_apply_of_apply_eq_smul _ _ _ _ (he i))
    L (le_max_right L₀ 0) γ hγ
  have hspan : spectralSubspaceLE (H N) E ≤ Submodule.span ℂ (b '' {i | γ ≤ g i}) := by
    refine (spectralSubspaceLE_le_span hsym E).trans (Submodule.span_mono ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr hβ.le)), rfl⟩
  intro ξ hξ hunit
  obtain ⟨hnorm, herr⟩ := hbound ξ (hspan hξ)
  rw [hunit, mul_one] at hnorm herr
  refine ⟨A ξ, hA ξ, hnorm, ?_⟩
  rw [norm_sub_rev]
  exact herr.trans (Real.sqrt_le_iff.mpr
    ⟨hε.le, (div_le_iff₀ hγ).2 (by simpa [mul_comm] using hdef)⟩)

section Effects

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

private theorem exists_preparation_of_rankOne_defect
    (D : StarSubalgebra ℂ (V →L[ℂ] V)) (Ω : V) {ξ : V} (hξ : ‖ξ‖ = 1)
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hd : dominationDefect D Ω (InnerProductSpace.rankOne ℂ ξ ξ) L ≤ ε ^ 2) :
    ∃ A ∈ Set.centralizer (D : Set (V →L[ℂ] V)), ‖A‖ ≤ √L ∧ ‖ξ - A Ω‖ ≤ ε := by
  classical
  have horth : Orthonormal ℂ ((↑) : ({ξ} : Set V) → V) := by
    rw [orthonormal_subtype_iff_ite]
    intro v hv w hw
    obtain rfl := Set.mem_singleton_iff.mp hv
    obtain rfl := Set.mem_singleton_iff.mp hw
    rw [ite_eq_left rfl, inner_self_eq_one_of_norm_eq_one hξ]
  obtain ⟨s, b, hs, hb⟩ := horth.exists_orthonormalBasis_extension
  let j : s := ⟨ξ, hs (Set.mem_singleton ξ)⟩
  have hj : b j = ξ := congrFun hb j
  let g (i : s) : ℝ := if j = i then 1 else 0
  have hg (i : s) : 0 ≤ g i := by simp [g, apply_ite]
  let G := InnerProductSpace.rankOne ℂ ξ ξ
  have hG (i : s) : G (b i) = (g i : ℂ) • b i := by
    rw [show G (b i) = ⟪ξ, b i⟫_ℂ • ξ from rfl, ← hj, orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : j = i
    · simp [g, h]
    · simp [g, h]
  obtain ⟨A, hA, hcol, herr⟩ := exists_column_le_dominationDefect D Ω b g hg G hG L hL
  refine ⟨A j, hA j, (A j).opNorm_le_bound (Real.sqrt_nonneg _) ?_, ?_⟩
  · intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hL]
    exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖A i x‖) (Finset.mem_univ j)).trans
      ((sum_star_mul_self_le_smul_one_iff A L).mp hcol x)
  · apply (sq_le_sq₀ (norm_nonneg _) hε).mp
    have h := Finset.single_le_sum
      (fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖(√(g i) : ℂ) • b i - A i Ω‖)
      (Finset.mem_univ j)
    simpa only [g, ite_eq_left rfl, Real.sqrt_one, Complex.ofReal_one, one_smul, hj]
      using h.trans (herr.trans hd)

end Effects

private theorem eventually_norm_compression_le_of_separation
    (D : ∀ N, StarSubalgebra ℂ (K N →L[ℂ] K N)) (Ω : ∀ N, K N)
    (U : ∀ N, Submodule ℂ (K N))
    (hsep : ∀ F : ∀ N, K N →L[ℂ] K N, (∀ N, F N ∈ D N ∧ 0 ≤ F N ∧ F N ≤ 1) →
      Tendsto (fun N ↦ (⟪Ω N, F N (Ω N)⟫_ℂ).re) atTop (𝓝 0) →
      Tendsto (fun N ↦ ‖(U N).starProjection ∘L F N ∘L (U N).starProjection‖) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ᶠ N in atTop, ∀ F ∈ D N, 0 ≤ F → F ≤ 1 →
      (⟪Ω N, F (Ω N)⟫_ℂ).re ≤ δ → ‖(U N).starProjection ∘L F ∘L (U N).starProjection‖ ≤ a := by
  classical
  by_contra! h
  let u (m : ℕ) : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
  have hu₀ (m : ℕ) : 0 < u m := by dsimp [u]; positivity
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_add_atTop_iff_nat 1).2 tendsto_natCast_atTop_atTop)
  obtain ⟨s, hs, hex⟩ := extraction_forall_of_frequently fun m ↦ h (u m) (hu₀ m)
  choose A hAD hA₀ hA₁ hAu hAa using hex
  let F (N : ℕ) : K N →L[ℂ] K N :=
    if hN : ∃ m, s m = N then hN.choose_spec ▸ A hN.choose else 0
  have hFs (m : ℕ) : F (s m) = A m := by
    have hm : ∃ k, s k = s m := ⟨m, rfl⟩
    change (if hN : ∃ k, s k = s m then hN.choose_spec ▸ A hN.choose else 0) = A m
    rw [dite_eq_left hm]
    have htransport (k : ℕ) (hk : s k = s m) :
        (hk ▸ A k : K (s m) →L[ℂ] K (s m)) = A m := by
      have heq : k = m := hs.injective hk
      subst k
      rfl
    exact htransport hm.choose hm.choose_spec
  have hF (N : ℕ) : F N ∈ D N ∧ 0 ≤ F N ∧ F N ≤ 1 := by
    by_cases hN : ∃ m, s m = N
    · obtain ⟨m, rfl⟩ := hN
      rw [hFs]
      exact ⟨hAD m, hA₀ m, hA₁ m⟩
    · simpa only [F, dite_eq_right hN] using
        (show (0 : K N →L[ℂ] K N) ∈ D N ∧ 0 ≤ (0 : K N →L[ℂ] K N) ∧
          (0 : K N →L[ℂ] K N) ≤ 1 from ⟨(D N).zero_mem, le_rfl, zero_le_one⟩)
  have hlim : Tendsto (fun N ↦ (⟪Ω N, F N (Ω N)⟫_ℂ).re) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun d hd ↦ Eventually.of_forall fun N ↦
      hd.trans_le ((nonneg_iff_isPositive.mp (hF N).2.1).re_inner_nonneg_right _), ?_⟩
    intro d hd
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 ((tendsto_order.1 hu).2 d hd)
    apply eventually_atTop.2 ⟨s m₀, fun N hN ↦ ?_⟩
    by_cases hr : ∃ m, s m = N
    · obtain ⟨m, rfl⟩ := hr
      rw [hFs]
      exact (hAu m).trans_lt (hm₀ m (hs.le_iff_le.mp hN))
    · simpa only [F, dite_eq_right hr, zero_apply, inner_zero_right, Complex.zero_re] using hd
  have he := hs.tendsto_atTop.eventually ((tendsto_order.1 (hsep F hF hlim)).2 a ha)
  obtain ⟨m, hm⟩ := he.exists
  change ‖(U (s m)).starProjection ∘L F (s m) ∘L (U (s m)).starProjection‖ < a at hm
  rw [hFs] at hm
  exact (not_lt_of_ge (hAa m).le) hm

/-- Uniform preparation below the cutoff is equivalent to separation by effects.
`module: domination-test.preparation_iff_separation` -/
theorem preparation_iff_separation
    (D : ∀ N, StarSubalgebra ℂ (K N →L[ℂ] K N)) (Ω : ∀ N, K N)
    (H : ∀ N, K N →L[ℂ] K N) (E : ℝ) :
    (∀ ε > 0, ∃ C : ℝ, ∀ᶠ N in atTop, ∀ ξ ∈ spectralSubspaceLE (H N) E, ‖ξ‖ = 1 →
      ∃ A ∈ Set.centralizer (D N : Set (K N →L[ℂ] K N)), ‖A‖ ≤ C ∧ ‖ξ - A (Ω N)‖ ≤ ε) ↔
    ∀ F : ∀ N, K N →L[ℂ] K N, (∀ N, F N ∈ D N ∧ 0 ≤ F N ∧ F N ≤ 1) →
      Tendsto (fun N ↦ (⟪Ω N, F N (Ω N)⟫_ℂ).re) atTop (𝓝 0) →
      Tendsto (fun N ↦ ‖(spectralSubspaceLE (H N) E).starProjection ∘L F N ∘L
        (spectralSubspaceLE (H N) E).starProjection‖) atTop (𝓝 0) := by
  let U (N : ℕ) := spectralSubspaceLE (H N) E
  constructor
  · intro hprep F hF hlim
    refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun _ ↦
      ha.trans_le (norm_nonneg _), ?_⟩
    intro a ha
    let r := √a / 3
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨C₀, hC₀⟩ := hprep r hr
    let C := max C₀ 1
    have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
    have hsmall := (tendsto_order.1 hlim).2 ((r / C) ^ 2) (by positivity)
    filter_upwards [hC₀, hsmall] with N hN hv
    have hp : ∀ ξ ∈ U N, ‖ξ‖ = 1 →
        ∃ A ∈ Set.centralizer (D N : Set (K N →L[ℂ] K N)),
          ‖A‖ ≤ C ∧ ‖ξ - A (Ω N)‖ ≤ r := by
      intro ξ hξ hn
      obtain ⟨A, hA, hAC, he⟩ := hN ξ hξ hn
      exact ⟨A, hA, hAC.trans (le_max_left _ _), he⟩
    obtain ⟨hFD, hF₀, hF₁⟩ := hF N
    have hs : √((⟪Ω N, F N (Ω N)⟫_ℂ).re) ≤ r / C :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hv.le⟩
    have hmul := (le_div_iff₀ hC).mp hs
    refine (compression_le_of_preparation (D N) (Ω N) (U N) hr.le hC.le hp hFD hF₀ hF₁).trans_lt ?_
    have hsq := Real.sq_sqrt ha.le
    have hupper : r + C * √((⟪Ω N, F N (Ω N)⟫_ℂ).re) ≤ √a * (2 / 3) := by
      rw [mul_comm C]
      dsimp [r] at hmul ⊢
      linarith
    refine ((sq_le_sq₀ (by positivity) (by positivity)).mpr hupper).trans_lt ?_
    rw [mul_pow, hsq]
    linarith
  · intro hsep ε hε
    obtain ⟨δ, hδ, he⟩ := eventually_norm_compression_le_of_separation D Ω U hsep
      (pow_pos hε 2)
    let L := δ⁻¹
    have hL : 0 ≤ L := by positivity
    refine ⟨√L, ?_⟩
    filter_upwards [he] with N hN ξ hξ hn
    apply exists_preparation_of_rankOne_defect (D N) (Ω N) hn hL hε.le
    apply dominationDefect_le_of_forall_effect _ _ _ ⟨0, (D N).zero_mem, le_rfl, zero_le_one⟩
    intro F hFD hF₀ hF₁
    have ht : LinearMap.trace ℂ (K N) (InnerProductSpace.rankOne ℂ ξ ξ ∘L F) = ⟪ξ, F ξ⟫_ℂ := by
      change traceₗ (InnerProductSpace.rankOne ℂ ξ ξ * F) = _
      rw [traceₗ_mul_comm, traceₗ_apply, mul_def, InnerProductSpace.comp_rankOne,
        InnerProductSpace.trace_rankOne]
    rw [ht]
    by_cases hv : (⟪Ω N, F (Ω N)⟫_ℂ).re ≤ δ
    · have h := (re_inner_le_norm_compression (U N) F hξ hn).trans (hN F hFD hF₀ hF₁ hv)
      exact (sub_le_self _ (mul_nonneg hL
        ((nonneg_iff_isPositive.mp hF₀).re_inner_nonneg_right _))).trans h
    · have h := re_inner_effect_le_one hF₁ hn
      have hm : 1 ≤ L * (⟪Ω N, F (Ω N)⟫_ℂ).re := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using le_of_not_ge hv)
      linarith [sq_nonneg ε]

private theorem re_trace_heat_effect_bounds {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {H F : V →L[ℂ] V} (hH : 0 ≤ H) (hF : F ≤ 1)
    {β₀ β Z : ℝ} (hβ₀ : β₀ < β)
    (hZ : (LinearMap.trace ℂ V (NormedSpace.exp (-β₀ • H) : V →L[ℂ] V)).re ≤ Z) (E : ℝ) :
    (LinearMap.trace ℂ V (NormedSpace.exp (-β • H) ∘L F)).re ≤ Z ∧
    (LinearMap.trace ℂ V (NormedSpace.exp (-β • H) ∘L F)).re ≤
      Z * ‖(spectralSubspaceLE H E).starProjection ∘L F ∘L
        (spectralSubspaceLE H E).starProjection‖ + Real.exp (-(β - β₀) * E) * Z := by
  have hp := (nonneg_iff_isPositive.mp hH).toLinearMap
  let b := hp.isSymmetric.eigenvectorBasis rfl
  let e := hp.isSymmetric.eigenvalues rfl
  let w (t : ℝ) (i) := Real.exp (-t * e i)
  have he (i) : H (b i) = (e i : ℂ) • b i := hp.isSymmetric.apply_eigenvectorBasis rfl i
  have hunit (i) : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hw₀ : ∑ i, w β₀ i ≤ Z := by
    have h := (re_trace_exp_neg_smul_comp_eq_sum H 1 β₀ b e he).symm
    simp only [one_def, comp_id, id_apply, inner_self_eq_one_of_norm_eq_one (hunit _),
      Complex.one_re, mul_one] at h
    exact h.le.trans hZ
  have hw : ∑ i, w β i ≤ Z := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hw₀
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hβ₀.le) (hp.nonneg_eigenvalues rfl i))
  rw [re_trace_exp_neg_smul_comp_eq_sum H F β b e he]
  constructor
  · apply le_trans _ hw
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_of_le_one_right (Real.exp_pos _).le (re_inner_effect_le_one hF (hunit i))
  · let U := spectralSubspaceLE H E
    let c := ‖U.starProjection ∘L F ∘L U.starProjection‖
    let k := Real.exp (-(β - β₀) * E)
    change ∑ i, w β i * (⟪b i, F (b i)⟫_ℂ).re ≤ Z * c + k * Z
    calc
      _ ≤ ∑ i, (w β i * c + k * w β₀ i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases le_or_gt (e i) E with hlow | hhigh
        · have hb : b i ∈ U := (eigenvectorBasis_mem_spectralSubspaceLE_iff
            hp.isSymmetric rfl).2 hlow
          exact (mul_le_mul_of_nonneg_left (re_inner_le_norm_compression U F hb (hunit i))
            (Real.exp_pos _).le).trans (le_add_of_nonneg_right (by positivity))
        · have hweight : w β i ≤ k * w β₀ i := by
            dsimp [w, k]
            rw [← Real.exp_add, Real.exp_le_exp]
            have h := mul_le_mul_of_nonneg_left hhigh.le (sub_nonneg.mpr hβ₀.le)
            linarith only [h, show -β * e i = -(β - β₀) * e i + -β₀ * e i by ring]
          exact (mul_le_of_le_one_right (Real.exp_pos _).le
            (re_inner_effect_le_one hF (hunit i))).trans
            (hweight.trans (le_add_of_nonneg_left (by positivity)))
      _ = (∑ i, w β i) * c + k * (∑ i, w β₀ i) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hw₀ (Real.exp_pos _).le)

-- The converse retains the vacuum normalization and positive inverse temperature in the interface.
set_option linter.unusedVariables false in
/-- Separation at every cutoff and a heat trace bound at a smaller inverse temperature imply the
vanishing domination test. `module: domination-test.converse` -/
theorem dominationTest_of_separation
    (D : ∀ N, StarSubalgebra ℂ (K N →L[ℂ] K N)) (Ω : ∀ N, K N) (hΩ : ∀ N, ‖Ω N‖ = 1)
    (H : ∀ N, K N →L[ℂ] K N) (hH : ∀ N, 0 ≤ H N) (β : ℝ) (hβ : 0 < β)
    (β₀ : ℝ) (hβ₀ : β₀ < β)
    (hZ : ∃ Z : ℝ, ∀ N, (LinearMap.trace ℂ (K N) (NormedSpace.exp (-β₀ • H N) :
      K N →L[ℂ] K N)).re ≤ Z)
    (hsep : ∀ (E : ℝ) (F : ∀ N, K N →L[ℂ] K N),
      (∀ N, F N ∈ D N ∧ 0 ≤ F N ∧ F N ≤ 1) →
      Tendsto (fun N ↦ (⟪Ω N, F N (Ω N)⟫_ℂ).re) atTop (𝓝 0) →
      Tendsto (fun N ↦ ‖(spectralSubspaceLE (H N) E).starProjection ∘L F N ∘L
        (spectralSubspaceLE (H N) E).starProjection‖) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ L : ℝ, ∀ᶠ N in atTop,
      dominationDefect (D N) (Ω N) (NormedSpace.exp (-β • H N)) L ≤ ε := by
  intro ε hε
  obtain ⟨Z₀, hZ₀⟩ := hZ
  let Z := max Z₀ 1
  have hZpos : 0 < Z := zero_lt_one.trans_le (le_max_right _ _)
  let a := ε / (2 * Z)
  have ha : 0 < a := by dsimp [a]; positivity
  let E := -Real.log a / (β - β₀)
  have hE : Real.exp (-(β - β₀) * E) = a := by
    have hdiff : β - β₀ ≠ 0 := (sub_pos.mpr hβ₀).ne'
    rw [show -(β - β₀) * E = Real.log a by dsimp [E]; field_simp, Real.exp_log ha]
  obtain ⟨δ, hδ, he⟩ := eventually_norm_compression_le_of_separation D Ω
    (fun N ↦ spectralSubspaceLE (H N) E) (hsep E) ha
  let L := Z / δ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L, ?_⟩
  filter_upwards [he] with N hN
  apply dominationDefect_le_of_forall_effect _ _ _ ⟨0, (D N).zero_mem, le_rfl, zero_le_one⟩
  intro F hFD hF₀ hF₁
  obtain ⟨htrace, hcompress⟩ := re_trace_heat_effect_bounds (hH N) hF₁ hβ₀
    ((hZ₀ N).trans (le_max_left Z₀ 1)) E
  let q := (⟪Ω N, F (Ω N)⟫_ℂ).re
  change _ - L * q ≤ ε
  by_cases hq : q ≤ δ
  · have hq₀ : 0 ≤ q := (nonneg_iff_isPositive.mp hF₀).re_inner_nonneg_right _
    apply (sub_le_self _ (mul_nonneg hL hq₀)).trans
    have hc := mul_le_mul_of_nonneg_left (hN F hFD hF₀ hF₁ hq) hZpos.le
    rw [hE] at hcompress
    have hscale : Z * a + a * Z = ε := by dsimp [a]; field_simp; ring
    exact hcompress.trans ((add_le_add hc (le_refl (a * Z))).trans_eq hscale)
  · have hmul : Z ≤ L * q := by
      exact (div_mul_cancel₀ Z hδ.ne').ge.trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge hq) hL)
    linarith

end CftAnyons
