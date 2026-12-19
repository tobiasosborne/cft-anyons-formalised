/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.ExpNegQuadratic
public import CftAnyons.Results.Limits.StripGeneratorCalculus.Resolvent

/-! # Difference quotients and the strip generator domain -/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : H →L[ℂ] H}

namespace StripGeneratorCalculus

private theorem difference_comparisons (h0 : 0 ≤ X) (h1 : X ≤ 1) {h : ℝ} (hh : 0 < h) :
    let R := logResolvent X
    let B := 1 - R
    let D : H →L[ℂ] H := h⁻¹ • (1 - X ^ h)
    (∀ v, ‖(D * R) v‖ ≤ ‖B v‖) ∧
      ∀ v, ‖(B * R - D * R ^ 2) v‖ ≤ h / 2 * ‖(B ^ 2) v‖ := by
  have hX : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  have hspec := spectrum_subset h0 h1
  let r := fun u : ℝ ↦ if u = 0 then 0 else (1 - Real.log u)⁻¹
  let b := fun u : ℝ ↦ 1 - r u
  let p := fun u : ℝ ↦ u ^ h
  let d := fun u : ℝ ↦ h⁻¹ * (1 - p u)
  have hr : ContinuousOn r (spectrum ℝ X) := continuousOn_resolvent.mono hspec
  have hb : ContinuousOn b (spectrum ℝ X) := continuousOn_const.sub hr
  have hp : ContinuousOn p (spectrum ℝ X) := (Real.continuous_rpow_const hh.le).continuousOn
  have hd : ContinuousOn d (spectrum ℝ X) :=
    continuousOn_const.mul (continuousOn_const.sub hp)
  have eB : 1 - logResolvent X = cfc b X := by
    rw [show logResolvent X = cfc r X from rfl, ← cfc_const_one ℝ X]
    exact (cfc_sub (f := fun _ ↦ 1) (g := r) X continuousOn_const hr).symm
  have eD : h⁻¹ • (1 - X ^ h) = cfc d X := by
    rw [CFC.rpow_eq_cfc_real h0, ← cfc_const_one ℝ X,
      ← cfc_sub (hf := continuousOn_const) (hg := hp),
      ← cfc_const_mul _ (fun u ↦ 1 - p u) X (continuousOn_const.sub hp)]
  have hs (u : ℝ) (hu : u ∈ spectrum ℝ X) :
      0 ≤ d u * r u ∧ d u * r u ≤ b u ∧
      0 ≤ b u * r u - d u * r u ^ 2 ∧
      b u * r u - d u * r u ^ 2 ≤ h / 2 * b u ^ 2 := by
    obtain ⟨hu0, hu1⟩ := hspec hu
    by_cases hz : u = 0
    · simp [r, b, d, p, hz, show 0 ≤ h / 2 by positivity]
    · have hpos := lt_of_le_of_ne hu0 (Ne.symm hz)
      let a := -Real.log u
      have ha : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos hu0 hu1)
      have hrpos : 0 ≤ r u := by simp [r, hz]; linarith
      have hb_eq : b u = a * r u := by
        dsimp [b, r, a]
        rw [ite_eq_right hz]
        field_simp [show 1 - Real.log u ≠ 0 by linarith [Real.log_nonpos hu0 hu1]]
        ring
      have hp_eq : p u = Real.exp (-(h * a)) := by
        change u ^ h = _
        rw [Real.rpow_def_of_pos hpos]
        congr 1
        dsimp [a]
        ring
      have hd0 : 0 ≤ d u := by
        have hle : Real.exp (-(h * a)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh.le ha))
        exact mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr (hp_eq.symm ▸ hle))
      have hd1 : d u ≤ a := by
        change h⁻¹ * (1 - p u) ≤ a
        rw [← div_eq_inv_mul, div_le_iff₀ hh, hp_eq]
        linarith [Real.one_sub_le_exp_neg (h * a)]
      have hd2 : a - d u ≤ h / 2 * a ^ 2 := by
        have he := Real.exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hh.le ha)
        rw [show d u = (1 - Real.exp (-(h * a))) / h by
          simp [d, hp_eq, div_eq_inv_mul]]
        apply (sub_le_iff_le_add).2
        rw [← sub_le_iff_le_add', le_div_iff₀ hh]
        nlinarith
      rw [hb_eq]
      refine ⟨mul_nonneg hd0 hrpos, mul_le_mul_of_nonneg_right hd1 hrpos, ?_, ?_⟩
      · rw [show a * r u * r u - d u * r u ^ 2 = (a - d u) * r u ^ 2 by ring]
        exact mul_nonneg (sub_nonneg.mpr hd1) (sq_nonneg _)
      · rw [show a * r u * r u - d u * r u ^ 2 = (a - d u) * r u ^ 2 by ring,
          mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
  dsimp only
  constructor
  · intro v
    rw [eD, eB, show logResolvent X = cfc r X from rfl, ← cfc_mul d r X hd hr]
    exact ContinuousLinearMap.norm_cfc_apply_le_of_abs_le hX (hd.mul hr) hb (fun u hu ↦ by
      change |d u * r u| ≤ |b u|
      rw [abs_of_nonneg (hs u hu).1, abs_of_nonneg ((hs u hu).1.trans (hs u hu).2.1)]
      exact (hs u hu).2.1) v
  · intro v
    rw [eD, eB, show logResolvent X = cfc r X from rfl, ← cfc_pow r 2 X hr,
      ← cfc_mul b r X hb hr, ← cfc_mul d (fun u ↦ r u ^ 2) X hd (hr.pow 2),
      ← cfc_sub (fun u ↦ b u * r u) (fun u ↦ d u * r u ^ 2) X
        (hb.mul hr) (hd.mul (hr.pow 2)), ← cfc_pow b 2 X hb]
    have hc : ContinuousOn (fun u ↦ h / 2 * b u ^ 2) (spectrum ℝ X) :=
      continuousOn_const.mul (hb.pow 2)
    have habs (u : ℝ) (hu : u ∈ spectrum ℝ X) :
        |b u * r u - d u * r u ^ 2| ≤ |h / 2 * b u ^ 2| := by
      rw [abs_of_nonneg (hs u hu).2.2.1, abs_of_nonneg (by positivity)]
      exact (hs u hu).2.2.2
    have he := ContinuousLinearMap.norm_cfc_apply_le_of_abs_le hX
      ((hb.mul hr).sub (hd.mul (hr.pow 2))) hc habs v
    rw [cfc_const_mul _ (fun u ↦ b u ^ 2) X (hb.pow 2), smul_apply, norm_smul,
      Real.norm_of_nonneg (by positivity)] at he
    exact he

private theorem tendsto_difference_mul_resolvent (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hi : Function.Injective X) (v : H) :
    Tendsto (fun h : ℝ ↦ (h⁻¹ • (1 - X ^ h) * logResolvent X) v)
      (𝓝[>] 0) (𝓝 ((1 - logResolvent X) v)) := by
  obtain ⟨hRi, hR0, hR1⟩ := resolvent_properties h0 h1 hi
  let R := logResolvent X
  let B : H →L[ℂ] H := 1 - R
  let T := fun h : ℝ ↦ h⁻¹ • (1 - X ^ h) * R
  have hd : DenseRange R := (IsSelfAdjoint.of_nonneg hR0).denseRange_of_injective hRi
  have hB : ‖B‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg B (sub_nonneg.mpr hR1)).2
    (sub_le_self _ hR0)
  apply ContinuousLinearMap.tendsto_apply_of_bounded_of_denseRange hd (C := 2) (by norm_num)
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh
    have hc := (difference_comparisons h0 h1 hh).1
    have hhT : ‖T h‖ ≤ 1 := (T h).opNorm_le_bound zero_le_one fun w ↦
      (hc w).trans (B.le_of_opNorm_le hB w)
    exact (norm_sub_le _ _).trans (by linarith)
  · intro w
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun h : ℝ ↦ h / 2 * ‖(B ^ 2) w‖) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ h / 2 * ‖(B ^ 2) w‖) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun h ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh
    rw [norm_sub_rev]
    exact (difference_comparisons h0 h1 hh).2 w

end StripGeneratorCalculus

open StripGeneratorCalculus

/-- Difference-quotient bounds and strong convergence on the generator domain.
`module: strip-generator-calculus.difference` -/
theorem stripGenerator_difference (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (h : ℝ) (hh : 0 < h) :
    (∀ x : (stripGenerator X).domain, ‖(x : H) - (X ^ h) x‖ ≤ h * ‖stripGenerator X x‖) ∧
    (∀ x (hx : x ∈ (stripGenerator X).domain)
      (hx' : stripGenerator X ⟨x, hx⟩ ∈ (stripGenerator X).domain),
      ‖stripGenerator X ⟨x, hx⟩ - h⁻¹ • (x - (X ^ h) x)‖ ≤
        h / 2 * ‖stripGenerator X ⟨_, hx'⟩‖) ∧
    ∀ x : (stripGenerator X).domain,
      Tendsto (fun σ : ℝ ↦ σ⁻¹ • ((x : H) - (X ^ σ) x)) (𝓝[>] 0)
        (𝓝 (stripGenerator X x)) := by
  have hi := (resolvent_properties h0 h1 hinj).1
  let R := logResolvent X
  let B : H →L[ℂ] H := 1 - R
  have happ (v : H) (hv : R v ∈ (stripGenerator X).domain) :
      stripGenerator X ⟨R v, hv⟩ = B v := stripGenerator_apply hi v hv
  obtain ⟨hfirst, hsecond⟩ := difference_comparisons h0 h1 hh
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := mem_stripGenerator_domain.mp hx
    change ‖R v - (X ^ h) (R v)‖ ≤ _
    rw [happ]
    have he := hfirst v
    change ‖h⁻¹ • (R v - (X ^ h) (R v))‖ ≤ ‖B v‖ at he
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), ← div_eq_inv_mul,
      div_le_iff₀ hh, mul_comm] at he
    exact he
  · intro x hx hx'
    let y := stripGenerator X ⟨x, hx⟩
    have hxy : R (x + y) = x := (mem_stripGraph_iff hi).mp
      ((stripGenerator X).mem_graph ⟨x, hx⟩)
    obtain ⟨w, hw⟩ := mem_stripGenerator_domain.mp (add_mem hx hx' :
      x + y ∈ (stripGenerator X).domain)
    have hxw : x = (R ^ 2) w := by rw [sq]; exact hxy.symm.trans (congrArg R hw.symm)
    have hyw : y = (B * R) w := by
      change y = B (R w)
      change R w = x + y at hw
      change y = R w - R (R w)
      rw [hw, hxy, add_sub_cancel_left]
    have hyw' : y = R (B w) := by
      have hc : Commute B R := (Commute.one_left _).sub_left (Commute.refl _)
      exact hyw.trans (DFunLike.congr_fun hc.eq w)
    have hyy : stripGenerator X ⟨y, hx'⟩ = (B ^ 2) w := by
      rw [show (⟨y, hx'⟩ : (stripGenerator X).domain) = ⟨R (B w), hyw' ▸ hx'⟩ from
        Subtype.ext hyw', happ, sq]
      rfl
    change ‖y - h⁻¹ • (x - (X ^ h) x)‖ ≤ h / 2 * ‖stripGenerator X ⟨y, hx'⟩‖
    rw [hyy, hyw, hxw]
    exact hsecond w
  · rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := mem_stripGenerator_domain.mp hx
    rw [happ]
    exact tendsto_difference_mul_resolvent h0 h1 hinj v

/-- Frequent boundedness of the difference quotients puts a vector in the generator domain
with the same bound. `module: strip-generator-calculus.domain_of_bounded` -/
theorem mem_domain_stripGenerator_of_bound (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (x : H) (C : ℝ)
    (hC : ∃ᶠ h in 𝓝[>] (0 : ℝ), ‖x - (X ^ h) x‖ ≤ h * C) :
    ∃ hx : x ∈ (stripGenerator X).domain, ‖stripGenerator X ⟨x, hx⟩‖ ≤ C := by
  let A := stripGenerator X
  let D : ℝ → H →L[ℂ] H := fun h ↦ h⁻¹ • (1 - X ^ h)
  have hA := generator_selfAdjoint h0 h1 hinj
  have hfreq : ∃ᶠ h in 𝓝[>] 0, ‖D h x‖ ≤ C := by
    refine (hC.and_eventually (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).mono ?_
    rintro h ⟨hle, hh⟩
    change 0 < h at hh
    change ‖h⁻¹ • (x - (X ^ h) x)‖ ≤ C
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), ← div_eq_inv_mul, div_le_iff₀ hh]
    simpa [mul_comm] using hle
  have hbound (v : A.domain) : ‖⟪x, A v⟫_ℂ‖ ≤ C * ‖v‖ := by
    have hd := (stripGenerator_difference X h0 h1 hinj 1 one_pos).2.2 v
    have ht : Tendsto (fun h : ℝ ↦ ‖⟪x, D h v⟫_ℂ‖) (𝓝[>] 0) (𝓝 ‖⟪x, A v⟫_ℂ‖) :=
      Tendsto.norm (tendsto_const_nhds.inner hd)
    apply le_of_tendsto_of_frequently ht
    refine hfreq.mono fun h hh ↦ ?_
    have hD : IsSelfAdjoint (D h) := (IsSelfAdjoint.all (h⁻¹)).smul
      (IsSelfAdjoint.sub (IsSelfAdjoint.one (H →L[ℂ] H))
        (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg))
    have hs : ⟪D h x, (v : H)⟫_ℂ = ⟪x, D h v⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD) _ _
    rw [← hs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  have hx : x ∈ A.adjoint.domain := by
    rw [A.mem_adjoint_domain_iff]
    exact (((innerₛₗ ℂ x).comp A.toFun).mkContinuous C hbound).continuous
  have he : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hx' : x ∈ A.domain := he ▸ hx
  refine ⟨hx', ?_⟩
  have hat (v : A.domain) : ⟪A ⟨x, hx'⟩, (v : H)⟫_ℂ = ⟪x, A v⟫_ℂ := by
    have hs : A.IsFormalAdjoint A := by
      have ht := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
      change A.adjoint.IsFormalAdjoint A at ht
      rwa [he] at ht
    exact hs ⟨x, hx'⟩ v
  have hb (v : H) : ‖⟪A ⟨x, hx'⟩, v⟫_ℂ‖ ≤ C * ‖v‖ := by
    have hc : IsClosed {w : H | ‖⟪A ⟨x, hx'⟩, w⟫_ℂ‖ ≤ C * ‖w‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    refine (hc.closure_subset_iff.mpr ?_) (hA.dense_domain v)
    intro w hw
    change ‖⟪A ⟨x, hx'⟩, w⟫_ℂ‖ ≤ _
    exact (congrArg norm (hat ⟨w, hw⟩)).trans_le (hbound ⟨w, hw⟩)
  have hb' := hb (A ⟨x, hx'⟩)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hb'
  change ‖A ⟨x, hx'⟩‖ ≤ C
  by_cases hn : ‖A ⟨x, hx'⟩‖ = 0
  · rw [hn]
    obtain ⟨h, hh⟩ := hfreq.exists
    exact (norm_nonneg _).trans hh
  · exact le_of_mul_le_mul_right (by simpa only [sq, mul_comm C] using hb')
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))

/-- Positive real powers converge strongly to the identity at exponent zero.
`module: strip-generator-calculus.powers` -/
theorem StripGeneratorCalculus.tendsto_rpow_apply (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hi : Function.Injective X) (v : H) :
    Tendsto (fun h : ℝ ↦ (X ^ h) v) (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨hR, hR0, _⟩ := resolvent_properties h0 h1 hi
  let R := logResolvent X
  have hd : DenseRange R := (IsSelfAdjoint.of_nonneg hR0).denseRange_of_injective hR
  have hX : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  have hr {h : ℝ} (hh : 0 < h) : ‖(X ^ h)‖ ≤ 1 := by
    rw [CFC.rpow_eq_cfc_real h0]
    apply norm_cfc_le zero_le_one
    intro u hu
    obtain ⟨hu0, hu1⟩ := spectrum_subset h0 h1 hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0 _)]
    exact Real.rpow_le_one hu0 hu1 hh.le
  change Tendsto (fun h : ℝ ↦ (X ^ h) v) _ (𝓝 ((1 : H →L[ℂ] H) v))
  apply ContinuousLinearMap.tendsto_apply_of_bounded_of_denseRange hd (C := 2) (by norm_num)
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh
    have hone : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (norm_sub_le _ _).trans (by linarith [hr hh])
  · intro w
    rw [one_apply_eq_self, tendsto_iff_norm_sub_tendsto_zero]
    let z : (stripGenerator X).domain := ⟨R w, mem_stripGenerator_domain.mpr ⟨w, rfl⟩⟩
    have he : Tendsto (fun h : ℝ ↦ h * ‖stripGenerator X z‖) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ h * ‖stripGenerator X z‖) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun h ↦ norm_nonneg _) ?_ he
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh
    rw [norm_sub_rev]
    exact (stripGenerator_difference X h0 h1 hi h hh).1 z

end CftAnyons
