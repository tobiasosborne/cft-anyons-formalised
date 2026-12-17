/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Approximate intertwining for continuous functional calculus -/

@[expose] public section

open scoped Topology InnerProductSpace Polynomial
open Filter Set ContinuousLinearMap NormedSpace

namespace ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The power defect is at most the number of steps times the one-step residual.
`module: annulus-propagation.power` -/
theorem norm_pow_comp_sub_le_of_positive_contractions {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (h0 : 0 ≤ A) (h1 : A ≤ 1) (Λ : K →L[ℂ] K)
    (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (X : K →L[ℂ] H) (k : ℕ) :
    ‖(A ^ k) ∘L X - X ∘L (Λ ^ k)‖ ≤ k * ‖A ∘L X - X ∘L Λ‖ := by
  let R := A ∘L X - X ∘L Λ
  have hA := (CStarAlgebra.norm_le_one_iff_of_nonneg A h0).2 h1
  have hΛ := (CStarAlgebra.norm_le_one_iff_of_nonneg Λ hΛ0).2 hΛ1
  induction k with
  | zero => simp [one_def]
  | succ k ih =>
    have hrec : (A ^ (k + 1)) ∘L X - X ∘L (Λ ^ (k + 1)) =
        A ∘L ((A ^ k) ∘L X - X ∘L (Λ ^ k)) + R ∘L (Λ ^ k) := by
      simp only [pow_succ' A, pow_succ' Λ, R, mul_def, comp_sub, sub_comp, comp_assoc]
      abel
    rw [hrec, Nat.cast_succ, add_mul, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (opNorm_comp_le _ _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) hA).trans ih
    · refine (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
      cases k with
      | zero => simpa only [pow_zero] using (IsStarProjection.one (K →L[ℂ] K)).norm_le
      | succ k => exact (norm_pow_le' Λ (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg _) hΛ)

private theorem spectrum_re_mem_unitInterval {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {T : A} (h0 : 0 ≤ T) (h1 : T ≤ 1) {z : ℂ} (hz : z ∈ spectrum ℂ T) :
    z.re ∈ Icc (0 : ℝ) 1 := by
  have hsa := IsSelfAdjoint.of_nonneg h0
  have hr := hsa.spectrumRestricts.apply_mem hz
  exact ⟨spectrum_nonneg_of_nonneg h0 hr, (CFC.le_one_iff (R := ℝ) T hsa).mp h1 z.re hr⟩

private noncomputable def intervalFunction (g : C(Icc (0 : ℝ) 1, ℂ)) (z : ℂ) : ℂ :=
  IccExtend zero_le_one g z.re

private theorem continuous_intervalFunction (g : C(Icc (0 : ℝ) 1, ℂ)) :
    Continuous (intervalFunction g) :=
  ((continuous_IccExtend_iff (h := zero_le_one)).2 g.continuous).comp Complex.continuous_re

private theorem norm_cfc_sub_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (T : A) (h0 : 0 ≤ T) (h1 : T ≤ 1) {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x - g x‖ ≤ d) :
    ‖cfc f T - cfc g T‖ ≤ d := by
  rw [← cfc_sub f g T hf.continuousOn hg.continuousOn]
  apply norm_cfc_le hd
  intro z hz
  have hs := spectrum_re_mem_unitInterval h0 h1 hz
  have he := (IsSelfAdjoint.of_nonneg h0).mem_spectrum_eq_re hz
  exact he.symm ▸ h z.re hs

private theorem norm_cfc_defect_sub_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (h0 : 0 ≤ A) (h1 : A ≤ 1) (Λ : K →L[ℂ] K)
    (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (X : K →L[ℂ] H) {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x - g x‖ ≤ d) :
    ‖(cfc f A ∘L X - X ∘L cfc f Λ) - (cfc g A ∘L X - X ∘L cfc g Λ)‖ ≤ 2 * ‖X‖ * d := by
  have he : (cfc f A ∘L X - X ∘L cfc f Λ) - (cfc g A ∘L X - X ∘L cfc g Λ) =
      (cfc f A - cfc g A) ∘L X - X ∘L (cfc f Λ - cfc g Λ) := by
    simp only [sub_comp, comp_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ ‖cfc f A - cfc g A‖ * ‖X‖ + ‖X‖ * ‖cfc f Λ - cfc g Λ‖ :=
      add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ ≤ d * ‖X‖ + ‖X‖ * d := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (norm_cfc_sub_le A h0 h1 hf hg hd h) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_cfc_sub_le Λ hΛ0 hΛ1 hf hg hd h) (norm_nonneg _))
    _ = _ := by ring

private theorem exists_complex_polynomial_approx (g : C(Icc (0 : ℝ) 1, ℂ)) {d : ℝ} (hd : 0 < d) :
    ∃ p : ℂ[X], ∀ x ∈ Icc (0 : ℝ) 1, ‖intervalFunction g x - p.eval (x : ℂ)‖ ≤ d := by
  let gr : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩
  let gi : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ (g x).im, Complex.continuous_im.comp g.continuous⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 gr (d / 2) (by positivity)
  obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap 0 1 gi (d / 2) (by positivity)
  refine ⟨p.map Complex.ofRealHom + Polynomial.C Complex.I * q.map Complex.ofRealHom, ?_⟩
  intro x hx
  let z := g ⟨x, hx⟩
  have hpr : |p.eval x - z.re| ≤ d / 2 :=
    ((p.toContinuousMapOn _ - gr).norm_coe_le_norm ⟨x, hx⟩).trans hp.le
  have hqi : |q.eval x - z.im| ≤ d / 2 :=
    ((q.toContinuousMapOn _ - gi).norm_coe_le_norm ⟨x, hx⟩).trans hq.le
  simp only [intervalFunction, Complex.ofReal_re, IccExtend_of_mem _ _ hx,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  rw [show Complex.ofRealHom = algebraMap ℝ ℂ from rfl, Polynomial.eval_map_algebraMap,
    Polynomial.eval_map_algebraMap]
  change ‖z - (Polynomial.aeval (algebraMap ℝ ℂ x) p +
    Complex.I * Polynomial.aeval (algebraMap ℝ ℂ x) q)‖ ≤ d
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  change ‖z - (((p.eval x : ℝ) : ℂ) + Complex.I * ((q.eval x : ℝ) : ℂ))‖ ≤ d
  have he : z - (((p.eval x : ℝ) : ℂ) + Complex.I * ((q.eval x : ℝ) : ℂ)) =
      -(↑(p.eval x - z.re) + ↑(q.eval x - z.im) * Complex.I) := by
    push_cast
    linear_combination -(Complex.re_add_im z)
  rw [he, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

section Functional

variable {ι : Type*} {l : Filter ι} {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

variable (A : ∀ i, H i →L[ℂ] H i) (h0 : ∀ i, 0 ≤ A i) (h1 : ∀ i, A i ≤ 1)
  (Λ : K →L[ℂ] K) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (X : ∀ i, K →L[ℂ] H i)

include h0 h1 hΛ0 hΛ1 in
private theorem tendsto_polynomial_comp_sub
    (hR : Tendsto (fun i ↦ ‖A i ∘L X i - X i ∘L Λ‖) l (𝓝 0)) (p : ℂ[X]) :
    Tendsto (fun i ↦ ‖cfc p.eval (A i) ∘L X i - X i ∘L cfc p.eval Λ‖) l (𝓝 0) := by
  let C := ∑ k ∈ p.support, ‖p.coeff k‖ * (k : ℝ)
  refine squeeze_zero' (g := fun i ↦ C * ‖A i ∘L X i - X i ∘L Λ‖)
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun i ↦ ?_) (by simpa using hR.const_mul C)
  have hleft (T : ℕ → (H i →L[ℂ] H i)) :
      (∑ k ∈ p.support, T k) ∘L X i = ∑ k ∈ p.support, T k ∘L X i :=
    map_sum ((compL ℂ K (H i) (H i)).flip (X i)) _ _
  have hright (T : ℕ → (K →L[ℂ] K)) :
      X i ∘L (∑ k ∈ p.support, T k) = ∑ k ∈ p.support, X i ∘L T k :=
    map_sum (compL ℂ K K (H i) (X i)) _ _
  simp only [cfc_polynomial p _ (IsSelfAdjoint.of_nonneg (h0 i)).isStarNormal,
    cfc_polynomial p _ (IsSelfAdjoint.of_nonneg hΛ0).isStarNormal, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum, Polynomial.sum, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, hleft, hright, ← Finset.sum_sub_distrib, smul_comp, comp_smul, ← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  simp only [C, Finset.sum_mul, norm_smul, mul_assoc]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (norm_pow_comp_sub_le_of_positive_contractions (A i) (h0 i) (h1 i) Λ hΛ0 hΛ1 (X i) k)
    (norm_nonneg _)

include h0 h1 hΛ0 hΛ1 in
/-- A fixed continuous function of the positive contractions has vanishing intertwining defect.
`module: annulus-propagation.functional` -/
theorem tendsto_cfc_comp_sub_apply
    (B : ℝ) (hX : ∀ᶠ i in l, ‖X i‖ ≤ B)
    (hR : Tendsto (fun i ↦ ‖A i ∘L X i - X i ∘L Λ‖) l (𝓝 0))
    (g : C(Icc (0 : ℝ) 1, ℂ)) :
    let ext : ℂ → ℂ := fun z ↦ IccExtend zero_le_one g z.re
    Tendsto (fun i ↦ ‖cfc ext (A i) ∘L X i - X i ∘L cfc ext Λ‖) l (𝓝 0) := by
  change Tendsto (fun i ↦ ‖cfc (intervalFunction g) (A i) ∘L X i -
    X i ∘L cfc (intervalFunction g) Λ‖) l (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := max 1 B
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let d := ε / (4 * M)
  have hd : 0 < d := by positivity
  obtain ⟨p, hp⟩ := exists_complex_polynomial_approx g hd
  have hP := (Metric.tendsto_nhds.mp
    (tendsto_polynomial_comp_sub A h0 h1 Λ hΛ0 hΛ1 X hR p)) (ε / 2) (by positivity)
  filter_upwards [hX, hP] with i hXi hPi
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hPi ⊢
  let F (f : ℂ → ℂ) := cfc f (A i) ∘L X i - X i ∘L cfc f Λ
  have hb : ‖F (intervalFunction g) - F p.eval‖ ≤ 2 * ‖X i‖ * d :=
    norm_cfc_defect_sub_le (A i) (h0 i) (h1 i) Λ hΛ0 hΛ1 (X i)
      (continuous_intervalFunction g) p.continuous hd.le hp
  calc
    ‖F (intervalFunction g)‖ ≤ ‖F (intervalFunction g) - F p.eval‖ + ‖F p.eval‖ :=
      norm_le_norm_sub_add _ _
    _ < 2 * M * d + ε / 2 := by
      refine add_lt_add_of_le_of_lt (hb.trans ?_) hPi
      gcongr
      exact hXi.trans (le_max_right _ _)
    _ = ε := by dsimp [d]; field_simp; ring

include h0 h1 hΛ0 hΛ1 in
/-- The continuous functional calculus defect tends to zero uniformly on a compact family.
`module: annulus-propagation.functional` -/
theorem eventually_norm_cfc_comp_sub_lt
    (B : ℝ) (hX : ∀ᶠ i in l, ‖X i‖ ≤ B)
    (hR : Tendsto (fun i ↦ ‖A i ∘L X i - X i ∘L Λ‖) l (𝓝 0))
    (𝒦 : Set C(Icc (0 : ℝ) 1, ℂ)) (h𝒦 : IsCompact 𝒦) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ g ∈ 𝒦,
      let ext : ℂ → ℂ := fun z ↦ IccExtend zero_le_one g z.re
      ‖cfc ext (A i) ∘L X i - X i ∘L cfc ext Λ‖ < ε := by
  intro ε hε
  let M := max 1 B
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let d := ε / (4 * M)
  have hd : 0 < d := by positivity
  obtain ⟨S, -, hS, hcover⟩ := h𝒦.finite_cover_balls hd
  let F (i : ι) (g : C(Icc (0 : ℝ) 1, ℂ)) :=
    cfc (intervalFunction g) (A i) ∘L X i - X i ∘L cfc (intervalFunction g) Λ
  have hclose : ∀ᶠ i in l, ∀ g ∈ S, ‖F i g‖ < ε / 2 := by
    apply (hS.eventually_all).2
    intro g _
    have hg := tendsto_cfc_comp_sub_apply A h0 h1 Λ hΛ0 hΛ1 X B hX hR g
    exact hg.eventually_lt_const (by positivity)
  filter_upwards [hX, hclose] with i hXi hi g hg
  change ‖F i g‖ < ε
  obtain ⟨q, hq, hdist⟩ := mem_iUnion₂.mp (hcover hg)
  have hn : ‖g - q‖ ≤ d := by
    exact (by simpa [Metric.mem_ball, dist_eq_norm] using hdist : ‖g - q‖ < d).le
  have hb := norm_cfc_defect_sub_le (A i) (h0 i) (h1 i) Λ hΛ0 hΛ1 (X i)
    (continuous_intervalFunction g) (continuous_intervalFunction q) hd.le
    (fun x hx ↦ by
      simpa only [intervalFunction, Complex.ofReal_re, IccExtend_of_mem _ _ hx, sub_zero,
        ContinuousMap.sub_apply] using
        ((g - q).norm_coe_le_norm ⟨x, hx⟩).trans hn)
  calc
    ‖F i g‖ ≤ ‖F i g - F i q‖ + ‖F i q‖ := norm_le_norm_sub_add _ _
    _ < 2 * M * d + ε / 2 := by
      refine add_lt_add_of_le_of_lt (hb.trans ?_) (hi q hq)
      gcongr
      exact hXi.trans (le_max_right _ _)
    _ = ε := by dsimp [d]; field_simp; ring

/-- Bounded nonnegative families converging uniformly to zero have suprema tending to zero. -/
theorem _root_.Filter.tendsto_iSup_of_eventually_uniform_nonneg {G : Type*} (F : ι → G → ℝ)
    (h0 : ∀ i g, 0 ≤ F i g) (hbound : ∀ i, BddAbove (range (F i)))
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ g, F i g < ε) :
    Tendsto (fun i ↦ ⨆ g, F i g) l (𝓝 0) := by
  by_cases hG : Nonempty G
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h (ε / 2) (by positivity)] with i hi
    have hle : (⨆ g, F i g) ≤ ε / 2 := ciSup_le fun g ↦ (hi g).le
    obtain ⟨g⟩ := hG
    have hnonneg : 0 ≤ ⨆ g, F i g := (h0 i g).trans (le_ciSup (hbound i) g)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  · let : IsEmpty G := not_nonempty_iff.mp hG
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ)) l (𝓝 0))

include h0 h1 hΛ0 hΛ1 in
/-- The supremum of the functional calculus defects over a compact family tends to zero.
`module: annulus-propagation.functional` -/
theorem tendsto_cfc_comp_sub
    (B : ℝ) (hX : ∀ᶠ i in l, ‖X i‖ ≤ B)
    (hR : Tendsto (fun i ↦ ‖A i ∘L X i - X i ∘L Λ‖) l (𝓝 0))
    (𝒦 : Set C(Icc (0 : ℝ) 1, ℂ)) (h𝒦 : IsCompact 𝒦) :
    Tendsto (fun i ↦ ⨆ g : 𝒦,
      let ext : ℂ → ℂ := fun z ↦ IccExtend zero_le_one g z.re
      ‖cfc ext (A i) ∘L X i - X i ∘L cfc ext Λ‖) l (𝓝 0) := by
  apply Filter.tendsto_iSup_of_eventually_uniform_nonneg _ (fun _ _ ↦ norm_nonneg _)
  · intro i
    obtain ⟨M, hM⟩ := h𝒦.isBounded.exists_norm_le
    refine ⟨2 * ‖X i‖ * max 0 M, ?_⟩
    rintro _ ⟨g, rfl⟩
    have hg : ∀ x ∈ Icc (0 : ℝ) 1, ‖intervalFunction g x - (0 : ℂ)‖ ≤ max 0 M := by
      intro x hx
      simpa only [intervalFunction, Complex.ofReal_re, IccExtend_of_mem _ _ hx, sub_zero,
        ContinuousMap.sub_apply] using
        (g.1.norm_coe_le_norm ⟨x, hx⟩).trans ((hM g g.2).trans (le_max_right _ _))
    change ‖cfc (intervalFunction g) (A i) ∘L X i -
      X i ∘L cfc (intervalFunction g) Λ‖ ≤ _
    simpa [cfc_const_zero] using
      norm_cfc_defect_sub_le (A i) (h0 i) (h1 i) Λ hΛ0 hΛ1 (X i)
        (continuous_intervalFunction g) continuous_const (le_max_left _ _) hg
  · intro ε hε
    filter_upwards [eventually_norm_cfc_comp_sub_lt A h0 h1 Λ hΛ0 hΛ1 X B hX hR 𝒦 h𝒦 ε hε]
      with i hi g
    exact hi g g.2

end Functional

/-- The calculus of the negative scalar exponential agrees with the operator exponential. -/
theorem _root_.CFC.cfc_exp_neg_smul {A : Type*} [CStarAlgebra A] (T : A)
    (hT : IsSelfAdjoint T) (t : ℝ) :
    cfc (fun d : ℝ ↦ Real.exp (-t * d)) T = exp (-t • T) := by
  rw [cfc_comp_const_mul (-t) Real.exp T (by fun_prop) hT]
  exact CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all _).smul hT)

/-- A higher moment bounds the error from inserting exponential damping into a lower moment. -/
theorem norm_undamped_sub_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] E) (hT : 0 ≤ T) (W : F →L[ℂ] E)
    {k m : ℕ} (hkm : k < m) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖(T ^ k - T ^ k * exp (-τ • T)) ∘L W‖ ≤ τ * (‖W‖ + ‖(T ^ m) ∘L W‖) := by
  let f (x : ℝ) := x ^ k * (1 - Real.exp (-τ * x))
  let g (x : ℝ) := 1 + x ^ m
  let r (x : ℝ) := f x / g (max 0 x)
  have hg (x : ℝ) : 0 < g (max 0 x) := add_pos_of_pos_of_nonneg zero_lt_one
    (pow_nonneg (le_max_left _ _) _)
  have hfcont : Continuous f := by unfold f; fun_prop
  have hgcont : Continuous g := by unfold g; fun_prop
  have hrcont : Continuous r := hfcont.div (hgcont.comp (continuous_const.max continuous_id))
    (fun x ↦ (hg x).ne')
  have hsa := IsSelfAdjoint.of_nonneg hT
  have ha : cfc f T = T ^ k - T ^ k * exp (-τ • T) := by
    have hc : f = fun x ↦ x ^ k - x ^ k * Real.exp (-τ * x) := by
      funext x
      simp only [f, mul_sub, mul_one]
    rw [hc, cfc_sub _ _ T (by fun_prop) (by fun_prop), cfc_mul _ _ T (by fun_prop) (by fun_prop),
      cfc_pow_id (R := ℝ) T k hsa, CFC.cfc_exp_neg_smul T hsa]
  have hb : cfc g T = 1 + T ^ m := by
    rw [show g = fun x : ℝ ↦ 1 + x ^ m from rfl, cfc_add T _ _ (by fun_prop) (by fun_prop),
      cfc_const_one (R := ℝ) T hsa, cfc_pow_id (R := ℝ) T m hsa]
  have he : cfc f T = cfc r T * cfc g T := by
    rw [← cfc_mul r g T hrcont.continuousOn hgcont.continuousOn]
    apply cfc_congr
    intro x hx
    have hx0 := spectrum_nonneg_of_nonneg hT hx
    simp only [r, max_eq_right hx0]
    exact (div_mul_cancel₀ _ (by dsimp [g]; positivity)).symm
  have hn : ‖cfc r T‖ ≤ τ := by
    apply norm_cfc_le hτ
    intro x hx
    have hx0 := spectrum_nonneg_of_nonneg hT hx
    have hxe : Real.exp (-τ * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hx0)
    have hlin : 1 - Real.exp (-τ * x) ≤ τ * x := by linarith [Real.add_one_le_exp (-τ * x)]
    have hpow : x ^ (k + 1) ≤ 1 + x ^ m := by
      rcases le_total x 1 with h | h
      · exact (pow_le_one₀ hx0 h).trans (le_add_of_nonneg_right (pow_nonneg hx0 _))
      · exact (pow_le_pow_right₀ h hkm).trans (le_add_of_nonneg_left zero_le_one)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hx0 _)
      (sub_nonneg.mpr hxe)) (hg x).le)]
    rw [max_eq_right hx0]
    apply (div_le_iff₀ (by dsimp [g]; positivity)).2
    calc
      _ ≤ x ^ k * (τ * x) := mul_le_mul_of_nonneg_left hlin (pow_nonneg hx0 _)
      _ = τ * x ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ τ * g x := mul_le_mul_of_nonneg_left hpow hτ
  rw [← ha, he, hb, mul_def, comp_assoc, add_comp, one_def, id_comp]
  calc
    _ ≤ ‖cfc r T‖ * ‖W + (T ^ m) ∘L W‖ := opNorm_comp_le _ _
    _ ≤ τ * (‖W‖ + ‖(T ^ m) ∘L W‖) := by gcongr; exact norm_add_le _ _

end ContinuousLinearMap
