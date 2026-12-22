/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.TimeTranslate
public import CftAnyons.Defs.VacuumScalingLimit
import CftAnyons.ForMathlib.UnitaryExponential
import CftAnyons.Results.Limits.OutputWords
import CftAnyons.Results.Limits.VacuumScalingLimit
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Products of reducing observables in physical time

This is L57 §2 for fixed operators of the limit space that commute with the projection to the
physical space, in every vacuum scaling limit. Ordered products of their time translates converge on
the physical space, with their adjoints and uniformly for bounded times, both for the represented
dynamics and for the dynamics of the stages extended by zero.

The proof treats a family `W k t` of contractions with adjoints `W k (-t)` that converges on the
physical space to a strongly continuous family. The private structure `StrongEvolution` collects
these properties, and both dynamics are examples.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Topology
open NormedSpace (exp)

namespace CftAnyons

local instance instCompleteSpaceReducingProducts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

section Abstract

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Contractions `W k t` of `G` with adjoints `W k (-t)` that converge on the range of `J`,
uniformly for bounded times, to a strongly continuous family `U t` of operators on `H`. -/
private structure StrongEvolution (J : H →ₗᵢ[ℂ] G) (W : ℕ → ℝ → G →L[ℂ] G) (U : ℝ → H →L[ℂ] H) :
    Prop where
  norm_le_one : ∀ k t, ‖W k t‖ ≤ 1
  adjoint_eq : ∀ k t, adjoint (W k t) = W k (-t)
  continuous_apply : ∀ ξ, Continuous fun t ↦ U t ξ
  eventually_lt : ∀ (T : ℝ) (ξ : H) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ T →
    ‖W k t (J ξ) - J (U t ξ)‖ < ε

namespace StrongEvolution

variable {J : H →ₗᵢ[ℂ] G} {W : ℕ → ℝ → G →L[ℂ] G} {U : ℝ → H →L[ℂ] H}

private theorem tendsto (P : StrongEvolution J W U) (t : ℝ) (ξ : H) :
    Tendsto (fun k ↦ W k t (J ξ)) atTop (𝓝 (J (U t ξ))) :=
  Metric.tendsto_nhds.2 fun ε hε ↦ (P.eventually_lt |t| ξ ε hε).mono fun k hk ↦ by
    rw [dist_eq_norm]; exact hk t le_rfl

private theorem norm_apply_le (P : StrongEvolution J W U) (k : ℕ) (t : ℝ) (v : G) :
    ‖W k t v‖ ≤ ‖v‖ :=
  ((W k t).le_of_opNorm_le (P.norm_le_one k t) v).trans_eq (one_mul _)

private theorem norm_limit_apply_le (P : StrongEvolution J W U) (t : ℝ) (ξ : H) :
    ‖U t ξ‖ ≤ ‖ξ‖ := by
  rw [← J.norm_map, ← J.norm_map ξ]
  exact le_of_tendsto (P.tendsto t ξ).norm (.of_forall fun k ↦ P.norm_apply_le k t _)

/-- The adjoints of the limits are the limits at the reversed times. -/
private theorem adjoint_limit [CompleteSpace H] (P : StrongEvolution J W U) (t : ℝ) :
    adjoint (U t) = U (-t) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
  rw [adjoint_inner_left, ← J.inner_map_map, ← J.inner_map_map]
  refine tendsto_nhds_unique (tendsto_const_nhds.inner (P.tendsto t η))
    (((P.tendsto (-t) ξ).inner tendsto_const_nhds).congr fun k ↦ ?_)
  rw [← P.adjoint_eq, adjoint_inner_left]

private theorem continuous_limit (P : StrongEvolution J W U) {Θ : Type*} [TopologicalSpace Θ]
    {s : Θ → ℝ} (hs : Continuous s) {w : Θ → H} (hw : Continuous w) :
    Continuous fun θ ↦ U (s θ) (w θ) := by
  have h : Continuous fun p : ℝ × H ↦ U p.1 p.2 :=
    continuous_prod_of_continuous_lipschitzWith' _ 1
      (fun t ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul] using
          P.norm_limit_apply_le t (x - y))
      P.continuous_apply
  exact h.comp (hs.prodMk hw)

/-- Uniform limits over a compact space of parameters are preserved by the evolution. -/
private theorem tendstoUniformly_apply (P : StrongEvolution J W U) {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] {s : Θ → ℝ} (hs : Continuous s) {v : ℕ → Θ → G} {w : Θ → H}
    (hw : Continuous w) (hv : TendstoUniformly v (fun θ ↦ J (w θ)) atTop) :
    TendstoUniformly (fun k θ ↦ W k (s θ) (v k θ)) (fun θ ↦ J (U (s θ) (w θ))) atTop := by
  obtain ⟨T, hT⟩ := (isCompact_range hs.abs).bddAbove
  rw [Metric.tendstoUniformly_iff] at hv ⊢
  intro ε hε
  obtain ⟨F, hF, hcov⟩ := Metric.totallyBounded_iff.1 (isCompact_range hw).totallyBounded (ε / 4)
    (by positivity)
  filter_upwards [hv (ε / 4) (by positivity), (eventually_all_finite hF).2 fun y _ ↦
    P.eventually_lt T y (ε / 4) (by positivity)] with k h1 h2 θ
  obtain ⟨y, hy, hyw⟩ := Set.mem_iUnion₂.1 (hcov ⟨θ, rfl⟩)
  have e1 := h1 θ
  have e2 := h2 y hy (s θ) (hT ⟨θ, rfl⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hyw
  rw [dist_comm, dist_eq_norm] at e1 ⊢
  have e3 := (P.norm_apply_le k (s θ) _).trans_lt e1
  have e4 := (P.norm_apply_le k (s θ) _).trans_lt ((J.norm_map (w θ - y)).trans_lt hyw)
  have e5 : ‖J (U (s θ) (w θ - y))‖ < ε / 4 :=
    (J.norm_map _).trans_lt ((P.norm_limit_apply_le _ _).trans_lt hyw)
  calc _ = ‖W k (s θ) (v k θ - J (w θ)) + W k (s θ) (J (w θ - y)) +
        (W k (s θ) (J y) - J (U (s θ) y)) - J (U (s θ) (w θ - y))‖ := by
        simp only [map_sub]; congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left norm_add₃_le _)
    _ < ε := by linarith

/-- Products of translates of operators that restrict to the range of `J` converge there, uniformly
over a compact space of parameters. -/
private theorem tendstoUniformly_words (P : StrongEvolution J W U) {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] {m : ℕ} (Z : Fin m → G →L[ℂ] G) (b : Fin m → H →L[ℂ] H)
    (hZ : ∀ i ξ, Z i (J ξ) = J (b i ξ)) {s : Fin m → Θ → ℝ} (hs : ∀ i, Continuous (s i)) (ξ : H) :
    (Continuous fun θ ↦ (List.ofFn fun i ↦ U (s i θ) ∘L b i ∘L U (-s i θ)).prod ξ) ∧
      TendstoUniformly
        (fun k θ ↦ (List.ofFn fun i ↦ W k (s i θ) * Z i * W k (-s i θ)).prod (J ξ))
        (fun θ ↦ J ((List.ofFn fun i ↦ U (s i θ) ∘L b i ∘L U (-s i θ)).prod ξ)) atTop := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, one_apply_eq_self]
    exact ⟨continuous_const, Metric.tendstoUniformly_iff.2 fun ε hε ↦
      .of_forall fun k θ ↦ by rwa [dist_self]⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (fun i ↦ Z i.succ) (fun i ↦ b i.succ) (fun i ↦ hZ _) fun i ↦ hs i.succ
    have h3 := P.continuous_limit (hs 0).neg h1
    have h4 := P.tendstoUniformly_apply (hs 0).neg h1 h2
    have h5 := (Z 0).uniformContinuous.comp_tendstoUniformly h4
    simp only [Function.comp_def, hZ] at h5
    simp only [List.ofFn_succ, List.prod_cons]
    exact ⟨P.continuous_limit (hs 0) ((b 0).continuous.comp h3),
      P.tendstoUniformly_apply (hs 0) ((b 0).continuous.comp h3) h5⟩

variable [CompleteSpace H]

/-- An operator that commutes with the projection to the range of `J` restricts to it. -/
private theorem apply_of_commute {Z : G →L[ℂ] G}
    (hZ : Commute Z (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap)) (ξ : H) :
    Z (J ξ) = J ((adjoint J.toContinuousLinearMap ∘L Z ∘L J.toContinuousLinearMap) ξ) := by
  have h1 : adjoint J.toContinuousLinearMap (J ξ) = ξ := ext_inner_left ℂ fun x ↦ by
    rw [adjoint_inner_right]; exact J.inner_map_map _ _
  have h2 := DFunLike.congr_fun hZ.eq (J ξ)
  change Z (J (adjoint J.toContinuousLinearMap (J ξ))) =
    J (adjoint J.toContinuousLinearMap (Z (J ξ))) at h2
  rwa [h1] at h2

/-- The adjoint of an ordered product is the product of the adjoints in the reversed order. -/
private theorem adjoint_prod_ofFn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {m : ℕ} (f : Fin m → E →L[ℂ] E) :
    adjoint (List.ofFn f).prod = (List.ofFn fun i ↦ adjoint (f i.rev)).prod := by
  induction m with
  | zero => simp only [List.ofFn_zero, List.prod_nil, ← star_eq_adjoint, star_one]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_singleton, ← star_eq_adjoint, star_mul, star_eq_adjoint, star_eq_adjoint, ih]
    simp only [Fin.rev_castSucc, Fin.rev_last]

/-- Products of translates of reducing operators converge with their adjoints, uniformly for bounded
times. -/
private theorem eventually_words (P : StrongEvolution J W U) {m : ℕ} (Z : Fin m → G →L[ℂ] G)
    (hZ : ∀ i, Commute (Z i) (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap))
    (T : ℝ) (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ T) →
      let y : G →L[ℂ] G := (List.ofFn fun i ↦ W k (t i) * Z i * W k (-t i)).prod
      let b : H →L[ℂ] H := (List.ofFn fun i ↦ U (t i) ∘L
        (adjoint J.toContinuousLinearMap ∘L Z i ∘L J.toContinuousLinearMap) ∘L U (-t i)).prod
      ‖y (J ξ) - J (b ξ)‖ < ε ∧ ‖adjoint y (J ξ) - J (adjoint b ξ)‖ < ε := by
  have hP : adjoint (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap) =
      J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap := by
    rw [adjoint_comp, adjoint_adjoint]
  have hZ' (i) : Commute (adjoint (Z i))
      (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap) := by
    have h := (hZ i).star_star
    rwa [star_eq_adjoint, star_eq_adjoint, hP] at h
  have h1 := (P.tendstoUniformly_words (Θ := Fin m → Set.Icc (-T) T) Z _
    (fun i ↦ apply_of_commute (hZ i)) (s := fun i θ ↦ θ i) (fun i ↦ by fun_prop) ξ).2
  have h2 := (P.tendstoUniformly_words (Θ := Fin m → Set.Icc (-T) T) (fun i ↦ adjoint (Z i.rev)) _
    (fun i ↦ apply_of_commute (hZ' i.rev)) (s := fun i θ ↦ θ i.rev) (fun i ↦ by fun_prop) ξ).2
  filter_upwards [Metric.tendstoUniformly_iff.1 h1 ε hε, Metric.tendstoUniformly_iff.1 h2 ε hε]
    with k h3 h4 t ht
  specialize h3 fun i ↦ ⟨t i, abs_le.1 (ht i)⟩
  specialize h4 fun i ↦ ⟨t i, abs_le.1 (ht i)⟩
  rw [dist_comm, dist_eq_norm] at h3 h4
  refine ⟨h3, ?_⟩
  simp only [adjoint_prod_ofFn, mul_def, adjoint_comp, adjoint_adjoint, P.adjoint_eq,
    P.adjoint_limit, neg_neg, comp_assoc] at h4 ⊢
  exact h4

end StrongEvolution

/-- For a self-adjoint operator `a` the adjoint of `exp (i t a)` is `exp (-i t a)`. -/
private theorem adjoint_exp_I_smul {a : G →L[ℂ] G} (ha : IsSelfAdjoint a) (t : ℝ) :
    adjoint (exp (((t : ℂ) * Complex.I) • a)) = exp ((((-t : ℝ) : ℂ) * Complex.I) • a) := by
  let _ : NormedAlgebra ℚ (G →L[ℂ] G) := .restrictScalars ℚ ℂ _
  rw [← star_eq_adjoint, NormedSpace.star_exp, star_smul, ha.star_eq]
  congr 2
  simp

end Abstract

/-- Ordered products of time translates of fixed operators of the limit space that commute with the
projection to the physical space converge there with their adjoints to the products of the time
translates of the compressions, uniformly for independent times in a bounded interval. The product
`y` is for the represented dynamics `σ k (exp (i t (h k)))` and the product `z` for the dynamics
`exp (i t π(h k))` of the stages, extended by zero to the limit space.
`module: reducing-products.words` -/
theorem IsVacuumScalingLimit.tendsto_reducing_words {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ k, FiniteDimensional ℂ (K k)]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hh : ∀ k, IsSelfAdjoint (h k))
    (hdyn : NetDynamics A.vacuum Rot X) {m : ℕ} (Z : Fin m → G →L[ℂ] G)
    (hZ : ∀ i, Commute (Z i) (J.toContinuousLinearMap ∘L adjoint J.toContinuousLinearMap))
    (T : ℝ) (ξ : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ T) →
      let R : ℝ → G →L[ℂ] G := fun s ↦ (j k).toContinuousLinearMap ∘L
        exp (((s : ℂ) * Complex.I) • O.π k (h k)) ∘L adjoint (j k).toContinuousLinearMap
      let y : G →L[ℂ] G := (List.ofFn fun i ↦ σ k (exp (((t i : ℂ) * Complex.I) • h k)) * Z i *
        σ k (exp (((-t i : ℂ) * Complex.I) • h k))).prod
      let z : G →L[ℂ] G := (List.ofFn fun i ↦ R (t i) * Z i * R (-t i)).prod
      let b : H →L[ℂ] H := (List.ofFn fun i ↦ timeTranslate X (t i)
        (adjoint J.toContinuousLinearMap ∘L Z i ∘L J.toContinuousLinearMap)).prod
      (‖y (J ξ) - J (b ξ)‖ < ε ∧ ‖adjoint y (J ξ) - J (adjoint b ξ)‖ < ε) ∧
        ‖z (J ξ) - J (b ξ)‖ < ε ∧ ‖adjoint z (J ξ) - J (adjoint b ξ)‖ < ε := by
  have hc := continuous_stripUnitary_apply X hdyn.nonneg hdyn.le_one hdyn.injective
  have P1 : StrongEvolution J (fun k t ↦ σ k (exp (((t : ℂ) * Complex.I) • h k)))
      (stripUnitary X) :=
    { norm_le_one := fun k t ↦ (NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans
        (NormedSpace.norm_exp_I_smul_le_one (hh k) t)
      adjoint_eq := fun k t ↦ by
        rw [StarAlgHom.map_exp_smul, StarAlgHom.map_exp_smul, adjoint_exp_I_smul ((hh k).map (σ k))]
      continuous_apply := hc
      eventually_lt := fun T ξ ε hε ↦ (Q.tendsto_evolution hh hdyn T ξ hε).mono
        fun k hk t ht ↦ (hk t ht).2 }
  have P2 : StrongEvolution J (fun k t ↦ (j k).toContinuousLinearMap ∘L
        exp (((t : ℂ) * Complex.I) • O.π k (h k)) ∘L adjoint (j k).toContinuousLinearMap)
      (stripUnitary X) :=
    { norm_le_one := fun k t ↦ opNorm_le_bound _ zero_le_one fun v ↦ by
        refine ((j k).norm_map _).trans_le ?_
        refine (le_of_opNorm_le _ (NormedSpace.norm_exp_I_smul_le_one ((hh k).map (O.π k)) t)
          _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_one)
        exact (le_of_opNorm_le _ ((adjoint.norm_map _).trans_le
          (j k).norm_toContinuousLinearMap_le) _).trans_eq (one_mul _)
      adjoint_eq := fun k t ↦ by
        rw [adjoint_comp, adjoint_comp, adjoint_adjoint, adjoint_exp_I_smul ((hh k).map (O.π k)),
          comp_assoc]
      continuous_apply := hc
      eventually_lt := fun T ξ ε hε ↦ (Q.tendsto_evolution hh hdyn T ξ hε).mono
        fun k hk t ht ↦ (hk t ht).1 }
  filter_upwards [P1.eventually_words Z hZ T ξ hε, P2.eventually_words Z hZ T ξ hε]
    with k h1 h2 t ht
  simp only [Complex.ofReal_neg] at h1 h2 ⊢
  exact ⟨h1 t ht, h2 t ht⟩

end CftAnyons
