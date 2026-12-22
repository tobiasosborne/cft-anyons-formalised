/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.SmearedProbe
public import CftAnyons.Defs.TimeTranslate
public import CftAnyons.Defs.VacuumScalingLimit
public import CftAnyons.ForMathlib.FourierDilation
import CftAnyons.Defs.StripUnitaryExponential
import CftAnyons.ForMathlib.UnitaryExponential
import CftAnyons.Results.Limits.OutputWords
import CftAnyons.Results.Limits.RepresentedAgreement
import CftAnyons.Results.Limits.VacuumScalingLimit
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# From full output on the stages to words in a vacuum scaling limit

Steps 1 to 7 of `scaling-limit-products`: represented time translates and averages, the passage from
full output convergence on the stages to ordered products in the representation, and the comparison
of averages for the shifted and the unshifted stage Hamiltonians.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Topology
open NormedSpace (exp)

namespace CftAnyons.ScalingLimitProducts

local instance instCompleteSpaceScalingLimitProducts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

section Algebra

variable {𝔄 E : Type*} [CStarAlgebra 𝔄] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Step <1>3: translates of represented observables under a shifted heat are represented. -/
theorem timeTranslate_exp_map [FiniteDimensional ℂ E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) {h : 𝔄}
    (hh : IsSelfAdjoint h) (δ : ℝ) (h0 : 0 ≤ exp (-(φ h + (δ : ℂ) • (1 : E →L[ℂ] E)))) (t : ℝ)
    (x : 𝔄) : timeTranslate (exp (-(φ h + (δ : ℂ) • 1))) t (φ x) =
      φ (exp (((t : ℂ) * Complex.I) • h) * x * exp (((-t : ℂ) * Complex.I) • h)) := by
  have hc : Complex.exp (Complex.I * (-t * δ : ℝ)) * Complex.exp (Complex.I * (t * δ : ℝ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [timeTranslate, stripUnitary_exp_neg_add _ (hh.map φ) δ h0,
    stripUnitary_exp_neg_add _ (hh.map φ) δ h0, map_mul, map_mul, StarAlgHom.map_exp_smul,
    StarAlgHom.map_exp_smul, Complex.ofReal_neg]
  ext v
  simp only [coe_comp, Function.comp_apply, smul_apply, map_smul, smul_smul, hc, one_smul,
    mul_apply_eq_comp]

/-- The adjoint of a represented element represents its star. -/
theorem adjoint_map [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) (y : 𝔄) :
    adjoint (φ y) = φ (star y) := by
  rw [map_star, star_eq_adjoint]

/-- Conjugation with `exp (i t h)` composes. -/
theorem exp_I_smul_add_mul (h : 𝔄) (t s : ℝ) (x : 𝔄) :
    exp ((((t + s : ℝ) : ℂ) * Complex.I) • h) * x * exp ((((-(t + s) : ℝ) : ℂ) * Complex.I) • h) =
      exp (((t : ℂ) * Complex.I) • h) * (exp (((s : ℂ) * Complex.I) • h) * x *
        exp ((((-s : ℝ) : ℂ) * Complex.I) • h)) * exp (((-t : ℂ) * Complex.I) • h) := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  have h1 (a b : ℂ) : exp (a • h) * exp (b • h) = exp ((a + b) • h) := by
    rw [add_smul, NormedSpace.exp_add_of_commute (((Commute.refl h).smul_left a).smul_right b)]
  simp only [mul_assoc, h1]
  simp only [← mul_assoc, h1]
  congr 3 <;> push_cast <;> ring_nf

/-- A bounded operator that solves the equation of the smeared probe is the smeared probe. -/
theorem smearedProbe_eq [CompleteSpace E] {X B W : E →L[ℂ] E} {f : ℝ → ℂ}
    (hW : ∀ v, W v = ∫ t, f t • timeTranslate X t B v) : smearedProbe X B f = W := by
  have h : ∃ W : E →L[ℂ] E, ∀ v, W v = ∫ t, f t • timeTranslate X t B v := ⟨W, hW⟩
  rw [smearedProbe, dite_eq_left h]
  ext v
  rw [h.choose_spec, hW]

/-- Conjugation with `exp (i t h)` does not increase the norm. -/
theorem norm_conj_exp_le {h : 𝔄} (hh : IsSelfAdjoint h) {x : 𝔄} {M : ℝ} (hx : ‖x‖ ≤ M)
    (t : ℝ) : ‖exp (((t : ℂ) * Complex.I) • h) * x * exp ((((-t : ℝ) : ℂ) * Complex.I) • h)‖ ≤ M :=
  calc _ ≤ 1 * ‖x‖ * 1 := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (NormedSpace.norm_exp_I_smul_le_one hh t) (norm_nonneg _)))
        (NormedSpace.norm_exp_I_smul_le_one hh (-t)) (norm_nonneg _) (by positivity))
    _ ≤ M := by rwa [one_mul, mul_one]

/-- The conjugate of an integrable function is integrable. -/
theorem integrable_conj {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable fun t ↦ starRingEnd ℂ (f t) :=
  (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hf

/-- A product of `m` elements of norm at most `M` is bounded in terms of `m` and `M`. -/
theorem norm_prod_ofFn_le {M : ℝ} {m : ℕ} (f : Fin m → 𝔄) (hf : ∀ i, ‖f i‖ ≤ M) :
    ‖(List.ofFn f).prod‖ ≤ max 1 M ^ m := by
  induction m with
  | zero => simpa using CStarRing.norm_coe_unitary_le_one (1 : unitary 𝔄)
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul ((hf 0).trans (le_max_right _ _))
      (ih _ fun i ↦ hf _) (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))

/-- Step <1>2 for the weights `ε⁻¹ g (t / ε)` in a Banach space. -/
theorem integrable_dilation_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : ℝ → ℂ} (hg : Integrable g) (ε : ℝ) {c : ℝ → F} (hc : Continuous c) {C : ℝ}
    (hC : ∀ t, ‖c t‖ ≤ C) : Integrable fun t : ℝ ↦ ((ε : ℂ)⁻¹ * g (t / ε)) • c t :=
  (hg.inv_mul_comp_div ε).smul_bdd C hc.aestronglyMeasurable (.of_forall hC)

/-- Step <1>2: the norm of an average with the weight `ε⁻¹ g (t / ε)`. -/
theorem norm_integral_dilation_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : ℝ → ℂ} (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) {c : ℝ → F} {C : ℝ}
    (hC : ∀ t, ‖c t‖ ≤ C) : ‖∫ t : ℝ, ((ε : ℂ)⁻¹ * g (t / ε)) • c t‖ ≤ (∫ t, ‖g t‖) * C := by
  rw [← integral_norm_inv_mul_comp_div g hε]
  refine (norm_integral_le_of_norm_le ((hg.inv_mul_comp_div ε).norm.mul_const C)
    (.of_forall fun t ↦ ?_)).trans_eq (integral_mul_const _ _)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

/-- A representation goes under the integral. -/
theorem map_integral_apply [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) {w : ℝ → ℂ}
    {c : ℝ → 𝔄} (hc : Integrable fun t ↦ w t • c t) (v : E) :
    φ (∫ t, w t • c t) v = ∫ t, w t • φ (c t) v := by
  let e : 𝔄 →L[ℂ] E := (ContinuousLinearMap.apply ℂ E v).comp
    ⟨φ.toAlgHom.toLinearMap, φ.continuous_of_cstarAlgebra⟩
  change e (∫ t, w t • c t) = _
  rw [← e.integral_comp_comm hc]
  exact integral_congr_ae (.of_forall fun t ↦ e.map_smul (w t) (c t))

end Algebra

section Words

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  [∀ k, FiniteDimensional ℂ (K k)] {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Step <1>6: ordered products over independent parameters converge in full output. -/
theorem fullOutput_prod_ofFn (P : HeatLimit atTop K G H)
    (hP : ∀ ξ, Tendsto (fun k ↦ P.emb k (adjoint (P.emb k).toContinuousLinearMap (P.limitEmb ξ)))
      atTop (𝓝 (P.limitEmb ξ))) {Θ : Type*} {m : ℕ} (B : Fin m → Θ → ∀ k, K k →L[ℂ] K k)
    (b : Fin m → Θ → H →L[ℂ] H) (hB : ∀ i, P.FullOutput (B i) (b i)) :
    P.FullOutput (fun (t : Fin m → Θ) k ↦ (List.ofFn fun i ↦ B i (t i) k).prod)
      (fun t ↦ (List.ofFn fun i ↦ b i (t i)).prod) := by
  induction m with
  | zero =>
    have h1 (ξ : H) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ _ : Fin 0 → Θ,
        ‖P.emb k (adjoint (P.emb k).toContinuousLinearMap (P.limitEmb ξ)) - P.limitEmb ξ‖ < ε :=
      (Metric.tendsto_nhds.1 (hP ξ) ε hε).mono fun k hk _ ↦ by rwa [← dist_eq_norm]
    refine ⟨⟨1, fun _ _ ↦ ?_, fun _ ↦ ?_⟩, fun ξ ↦ ?_, fun ξ ↦ ?_, fun ξ ε hε ↦ ?_,
      fun ξ ε hε ↦ ?_⟩
    · exact ContinuousLinearMap.norm_id_le
    · exact ContinuousLinearMap.norm_id_le
    · exact (Set.finite_range _).totallyBounded
    · exact (Set.finite_range _).totallyBounded
    · simp only [List.ofFn_zero, List.prod_nil]
      exact h1 ξ ε hε
    · simp only [List.ofFn_zero, List.prod_nil, ContinuousLinearMap.one_def, adjoint_id]
      exact h1 ξ ε hε
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact ((hB 0).comp (ih _ _ fun i ↦ hB i.succ)).reindex fun t : Fin (m + 1) → Θ ↦
      (t 0, fun i ↦ t i.succ)

end Words

section Limit

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [∀ k, FiniteDimensional ℂ (K k)]
  {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
  {X : H →L[ℂ] H}

/-- Step <1>4: bounded observables that converge in the representation converge on the stages. -/
theorem tendsto_stage {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)} (Q : IsVacuumScalingLimit L h A X j J σ)
    (x : ∀ k, O.𝔄 k) (M : ℝ) (hM : ∀ k, ‖x k‖ ≤ M) (ζ : G) {ζ' : G}
    (hx : Tendsto (fun k ↦ σ k (x k) ζ) atTop (𝓝 ζ')) :
    Tendsto (fun k ↦ j k (O.π k (x k) (adjoint (j k).toContinuousLinearMap ζ))) atTop (𝓝 ζ') := by
  have h2 : Tendsto (fun k ↦ σ k (x k) ζ -
      j k (O.π k (x k) (adjoint (j k).toContinuousLinearMap ζ))) atTop (𝓝 0) :=
    Metric.tendsto_nhds.2 fun ε hε ↦
      (Q.eventually_norm_represented_sub_lt M ζ hε).mono fun k hk ↦ by
        rw [dist_zero_right]; exact hk _ (hM k)
  simpa using hx.sub h2

/-- Steps <1>5 and <1>6: full output on the stages gives products in the representation. -/
theorem eventually_words (P : HeatLimit atTop K G H) {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X P.emb P.limitEmb σ) {m : ℕ} (T : ℝ)
    (z : Fin m → ℝ → ∀ k, O.𝔄 k) (c : Fin m → ℝ → H →L[ℂ] H) (M : ℝ) (hM : ∀ i t k, ‖z i t k‖ ≤ M)
    (hz : ∀ i, P.FullOutput (Θ := Set.Icc (-T) T) (fun t k ↦ O.π k (z i t k)) (fun t ↦ c i t))
    (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ T) →
      ‖σ k (List.ofFn fun i ↦ z i (t i) k).prod (P.limitEmb ξ) -
        P.limitEmb ((List.ofFn fun i ↦ c i (t i)).prod ξ)‖ < ε ∧
      ‖σ k (star (List.ofFn fun i ↦ z i (t i) k).prod) (P.limitEmb ξ) -
        P.limitEmb (adjoint (List.ofFn fun i ↦ c i (t i)).prod ξ)‖ < ε := by
  have h1 := fullOutput_prod_ofFn P (fun ξ ↦ by
    simpa using tendsto_stage Q (fun _ ↦ 1) 1
      (fun k ↦ CStarRing.norm_coe_unitary_le_one (1 : unitary (O.𝔄 k))) (P.limitEmb ξ)
      (by simp)) _ _ hz
  obtain ⟨h2, h3⟩ := HeatLimit.FullOutput.represented P
    (fun (t : Fin m → Set.Icc (-T) T) k ↦ σ k (List.ofFn fun i ↦ z i (t i) k).prod)
    (fun t k ↦ O.π k (List.ofFn fun i ↦ z i (t i) k).prod) _ (max 1 M ^ m)
    (fun t k ↦ (NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans
      (norm_prod_ofFn_le _ fun i ↦ hM i _ k))
    (fun t k ψ ↦ Q.rep_emb k _ ψ)
    (fun t k ψ ↦ by rw [adjoint_map, adjoint_map, Q.rep_emb])
    (by simpa only [map_list_prod, List.map_ofFn, Function.comp_def] using h1)
  filter_upwards [h2 ξ ε hε, h3 ξ ε hε] with k h4 h5 t ht
  have h6 := h5 fun i ↦ ⟨t i, abs_le.1 (ht i)⟩
  rw [adjoint_map] at h6
  exact ⟨h4 fun i ↦ ⟨t i, abs_le.1 (ht i)⟩, h6⟩

/-- Step <1>7: energy shifts that tend to zero do not change the averages. -/
theorem tendsto_average_sub (P : HeatLimit atTop K G H) (hh : ∀ k, IsSelfAdjoint (h k))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hP : ∀ k, P.heat k = exp (-(O.π k (h k) + (δ k : ℂ) • 1))) {g : ℝ → ℂ} (hg : Integrable g)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 : Tendsto η atTop (𝓝 0)) (ζ : G) :
    Tendsto (fun k ↦ P.emb k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
        stripUnitary (P.heat k) t (adjoint (P.emb k).toContinuousLinearMap ζ)) -
      P.emb k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • exp (((t : ℂ) * Complex.I) • O.π k (h k))
        (adjoint (P.emb k).toContinuousLinearMap ζ))) atTop (𝓝 0) := by
  let p (k) (t : ℝ) : ℝ := ‖Complex.exp (Complex.I * (t * δ k : ℝ)) - 1‖
  have hp2 (k t) : p k t ≤ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  have hpc (k) : Continuous (p k) := by fun_prop
  have hlim : Tendsto (fun k ↦ (∫ u, ‖g u‖ * p k (η k * u)) * ‖ζ‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ∫ u, ‖g u‖ * p k (η k * u)) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖g u‖ * 2)
        (fun k ↦ hg.norm.aestronglyMeasurable.mul
          ((hpc k).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (hg.norm.mul_const 2) (fun k ↦ .of_forall fun u ↦ ?_) (.of_forall fun u ↦ ?_)
      · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hp2 k _) (norm_nonneg _)
      · have h2 : Tendsto (fun k ↦ η k * u * δ k) atTop (𝓝 0) := by
          simpa using (hη0.mul_const u).mul hδ
        have h3 : Continuous fun s : ℝ ↦ ‖g u‖ * ‖Complex.exp (Complex.I * (s : ℝ)) - 1‖ := by
          fun_prop
        have h4 := (h3.tendsto 0).comp h2
        rwa [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, norm_zero, mul_zero] at h4
    simpa using h1.mul_const ‖ζ‖
  refine squeeze_zero_norm (fun k ↦ ?_) hlim
  set v := adjoint (P.emb k).toContinuousLinearMap ζ with hv
  have hvn : ‖v‖ ≤ ‖ζ‖ := (ContinuousLinearMap.le_of_opNorm_le _ ((adjoint.norm_map _).trans_le
    (P.emb k).norm_toContinuousLinearMap_le) _).trans_eq (one_mul _)
  have hsa : IsSelfAdjoint (O.π k (h k)) := (hh k).map _
  have hU (t : ℝ) : stripUnitary (P.heat k) t =
      Complex.exp (Complex.I * (t * δ k : ℝ)) • exp (((t : ℂ) * Complex.I) • O.π k (h k)) := by
    rw [hP k, stripUnitary_exp_neg_add _ hsa _ (hP k ▸ P.heat_nonneg k)]
  have hUv (t : ℝ) : ‖exp (((t : ℂ) * Complex.I) • O.π k (h k)) v‖ ≤ ‖ζ‖ :=
    (ContinuousLinearMap.le_of_opNorm_le _ (NormedSpace.norm_exp_I_smul_le_one hsa t) v).trans
      ((one_mul _).trans_le hvn)
  have hUc : Continuous fun t : ℝ ↦ exp (((t : ℂ) * Complex.I) • O.π k (h k)) v :=
    (ContinuousLinearMap.apply ℂ (K k) v).continuous.comp (NormedSpace.continuous_exp_I_smul _)
  rw [← map_sub, (P.emb k).norm_map, ← integral_sub
    (integrable_dilation_smul hg (η k) (C := ‖ζ‖)
      (by simp only [hU, smul_apply]; fun_prop)
      (fun t ↦ by
        rw [hU, smul_apply, norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hUv t))
    (integrable_dilation_smul hg (η k) hUc hUv),
    ← integral_norm_inv_mul_comp_div_mul g (p k) (hη k), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((hg.inv_mul_comp_div (η k)).norm.mul_bdd (c := 2)
    (hpc k).aestronglyMeasurable (.of_forall fun t ↦ ?_)).mul_const _) (.of_forall fun t ↦ ?_)
  · rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hp2 k t
  · rw [← smul_sub, hU, smul_apply]
    nth_rewrite 2 [← one_smul ℂ (exp (((t : ℂ) * Complex.I) • O.π k (h k)) v)]
    rw [← sub_smul, norm_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hUv t) (norm_nonneg _))
      (norm_nonneg _)

/-- Step <1>7: the averages of the shifted and of the unshifted evolution have the same limits. -/
theorem tendsto_average_iff (P : HeatLimit atTop K G H) (hh : ∀ k, IsSelfAdjoint (h k))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hP : ∀ k, P.heat k = exp (-(O.π k (h k) + (δ k : ℂ) • 1))) {g : ℝ → ℂ} (hg : Integrable g)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 : Tendsto η atTop (𝓝 0)) (ζ ζ' : G) :
    Tendsto (fun k ↦ P.emb k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
        stripUnitary (P.heat k) t (adjoint (P.emb k).toContinuousLinearMap ζ))) atTop (𝓝 ζ') ↔
      Tendsto (fun k ↦ P.emb k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
        exp (((t : ℂ) * Complex.I) • O.π k (h k))
          (adjoint (P.emb k).toContinuousLinearMap ζ))) atTop (𝓝 ζ') := by
  have h1 := tendsto_average_sub P hh hδ hP hg hη hη0 ζ
  refine ⟨fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · simpa only [sub_sub_cancel, sub_zero] using h2.sub h1
  · simpa only [sub_add_cancel, zero_add] using h1.add h2

end Limit

end CftAnyons.ScalingLimitProducts
