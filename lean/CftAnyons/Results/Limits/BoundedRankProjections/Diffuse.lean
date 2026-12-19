/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MinimalProjection
public import CftAnyons.ForMathlib.ProjectionCoefficients
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Projections in diffuse algebras -/

@[expose] public section

open scoped InnerProductSpace
open ContinuousLinearMap

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "𝓑" => H →L[ℂ] H

private theorem re_real_smul (c : ℝ) (z : ℂ) : (c • z).re = c * z.re :=
  RCLike.smul_re c z

omit [CompleteSpace H] in
private theorem re_inner_self (v : H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) v

private def supported (q : 𝓑) (hq : IsSelfAdjoint q) : NonUnitalStarSubalgebra ℂ 𝓑 where
  carrier := {a | q * a = a ∧ a * q = a}
  zero_mem' := by simp
  add_mem' ha hb := by
    exact ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
  mul_mem' ha hb := ⟨by rw [← mul_assoc, ha.1], by rw [mul_assoc, hb.2]⟩
  smul_mem' c a ha := ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩
  star_mem' ha := ⟨by simpa only [star_mul, hq.star_eq] using congrArg star ha.2,
    by simpa only [star_mul, hq.star_eq] using congrArg star ha.1⟩

private theorem eq_mul_posPart_of_eq_mul {q y : 𝓑} (hq : IsSelfAdjoint q)
    (hy : IsSelfAdjoint y) (hc : q * y = y) : q * y⁺ = y⁺ ∧ y⁻ * q = y⁻ := by
  let S := supported q hq
  let : IsClosed (S : Set 𝓑) := (isClosed_eq (continuous_const.mul continuous_id)
    continuous_id).inter (isClosed_eq (continuous_id.mul continuous_const) continuous_id)
  have hyS : y ∈ S := ⟨hc, by simpa only [star_mul, hq.star_eq, hy.star_eq] using congrArg star hc⟩
  exact ⟨(cfcₙ_mem (·⁺ : ℝ → ℝ) (s := S) hyS).1, (cfcₙ_mem (·⁻ : ℝ → ℝ) (s := S) hyS).2⟩

private theorem posPart_mem (M : VonNeumannAlgebra H) {y : 𝓑} (hy : y ∈ M) : y⁺ ∈ M := by
  let S := M.toStarSubalgebra
  let : IsClosed (S : Set 𝓑) := by
    change IsClosed (M : Set 𝓑)
    rw [← M.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  exact cfcₙ_mem (·⁺ : ℝ → ℝ) (s := S) hy

private theorem exists_range_projection (M : VonNeumannAlgebra H) (z : 𝓑) (hz : z ∈ M) :
    ∃ e : 𝓑, e ∈ M ∧ IsStarProjection e ∧ (z ≠ 0 → e ≠ 0) ∧
      (∀ w : 𝓑, w * z = 0 → w * e = 0) ∧
      (∀ q : 𝓑, q * z = z → q * e = e) := by
  let L := z.range.topologicalClosure
  let : CompleteSpace L := z.range.isClosed_topologicalClosure.completeSpace_coe
  let e := L.starProjection
  have he : IsStarProjection e := isStarProjection_starProjection
  refine ⟨e, (VonNeumannAlgebra.IsStarProjection.mem_iff he M).mpr ?_, he, ?_, ?_, ?_⟩
  · intro d hd
    change ∀ v ∈ e.range, d v ∈ e.range
    rw [L.range_starProjection]
    apply Set.MapsTo.closure _ d.continuous
    rintro _ ⟨v, rfl⟩
    exact ⟨d v, DFunLike.congr_fun ((M.mem_commutant_iff.mp hd) z hz) v⟩
  · intro hn he0
    apply hn
    ext1 v
    have hv : z v ∈ L := z.range.le_topologicalClosure ⟨v, rfl⟩
    have hh : e (z v) = z v := L.starProjection_eq_self_iff.mpr hv
    rw [he0, zero_apply] at hh
    exact hh.symm
  · intro w hw
    have hw' : ∀ v ∈ L, w v = 0 := by
      have hh : Set.MapsTo w (z.range : Set H) ({0} : Set H) := by
        rintro _ ⟨v, rfl⟩
        exact DFunLike.congr_fun hw v
      exact fun v hv ↦ hh.closure_left w.continuous isClosed_singleton hv
    ext1 v
    exact hw' _ (L.starProjection_apply_mem v)
  · intro q hq
    have hq' : ∀ v ∈ L, q v = v := by
      have hh : Set.MapsTo (⇑(q - (1 : 𝓑))) (z.range : Set H) ({0} : Set H) := by
        rintro _ ⟨v, rfl⟩
        rw [Set.mem_singleton_iff]
        change q (z v) - z v = 0
        have hv : q (z v) = z v := DFunLike.congr_fun hq v
        rw [hv, sub_self]
      intro v hv
      have heq : (q - 1) v = 0 := hh.closure_left (q - 1).continuous isClosed_singleton hv
      exact sub_eq_zero.mp heq
    exact ext fun v ↦ hq' _ (L.starProjection_apply_mem v)

private theorem inner_eq_on_projection_of_eq_on_unit {q a : 𝓑} (hq : IsStarProjection q)
    (hqa : q * a = a) (haq : a * q = a) (c : ℝ)
    (h : ∀ v, q v = v → ‖v‖ = 1 → (⟪v, a v⟫_ℂ).re = c) (v : H) :
    (⟪v, a v⟫_ℂ).re = c * (⟪v, q v⟫_ℂ).re := by
  have hv : (⟪v, a v⟫_ℂ).re = (⟪q v, a (q v)⟫_ℂ).re := by
    have he := DFunLike.congr_fun haq v
    change a (q v) = a v at he
    rw [he, ← adjoint_inner_right, ← star_eq_adjoint, hq.isSelfAdjoint.star_eq]
    have hi : q (a v) = a v := DFunLike.congr_fun hqa v
    rw [hi]
  rw [hv, re_inner_apply_of_isStarProjection hq]
  by_cases hz : q v = 0
  · simp [hz]
  let w := ‖q v‖⁻¹ • q v
  have hwq : q w = w := by
    rw [show w = ‖q v‖⁻¹ • q v by rfl, map_smul_of_tower]
    exact congrArg (‖q v‖⁻¹ • ·) (DFunLike.congr_fun hq.isIdempotentElem.eq v)
  have hn : ‖q v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖q v‖⁻¹ • q v by rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hn
  have hqv : ‖q v‖ • w = q v := by simp [w, smul_smul, hn]
  rw [← hqv, map_smul_of_tower, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
    re_real_smul, re_real_smul, norm_smul, hw, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  rw [h w hwq hw]
  ring

private theorem exists_distinct_coefficients {q a : 𝓑} (hq : IsStarProjection q) (hn : q ≠ 0)
    (ha : IsSelfAdjoint a) (hqa : q * a = a) (haq : a * q = a)
    (hns : ∀ c : ℂ, a ≠ c • q) :
    ∃ u v, q u = u ∧ q v = v ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (⟪u, a u⟫_ℂ).re < (⟪v, a v⟫_ℂ).re := by
  by_contra! h
  obtain ⟨u, hu, hun⟩ := exists_norm_eq_one_of_isStarProjection hq hn
  let c := (⟪u, a u⟫_ℂ).re
  have he := inner_eq_on_projection_of_eq_on_unit hq hqa haq c fun v hv hvn ↦
    le_antisymm (h u v hu hv hun hvn) (h v u hv hu hvn hun)
  apply hns (c : ℂ)
  have hh (v : H) : ⟪a v, v⟫_ℂ = ⟪(c • q : 𝓑) v, v⟫_ℂ := by
    have h₁ : ((⟪a v, v⟫_ℂ).re : ℂ) = ⟪a v, v⟫_ℂ :=
      (isSelfAdjoint_iff_isSymmetric.mp ha).coe_re_inner_apply_self v
    have hcs : IsSelfAdjoint (c • q) := (IsSelfAdjoint.all c).smul hq.isSelfAdjoint
    have h₂ : ((⟪(c • q : 𝓑) v, v⟫_ℂ).re : ℂ) = ⟪(c • q : 𝓑) v, v⟫_ℂ :=
      (isSelfAdjoint_iff_isSymmetric.mp hcs).coe_re_inner_apply_self v
    rw [← h₁, ← h₂]
    congr 1
    rw [show (⟪a v, v⟫_ℂ).re = (⟪v, a v⟫_ℂ).re from inner_re_symm (𝕜 := ℂ) _ _,
      smul_apply, inner_smul_left_eq_smul, re_real_smul,
      show (⟪q v, v⟫_ℂ).re = (⟪v, q v⟫_ℂ).re from inner_re_symm (𝕜 := ℂ) _ _]
    exact he v
  exact coe_inj.mp (ext_inner_map _ _ |>.mp hh)

private theorem exists_nonscalar_selfAdjoint {q b : 𝓑} (hq : IsStarProjection q)
    (hb : ∀ c : ℂ, q * b * q ≠ c • q) :
    ∃ a : 𝓑, (∀ M : VonNeumannAlgebra H, q ∈ M → b ∈ M → a ∈ M) ∧
      IsSelfAdjoint a ∧ q * a = a ∧ a * q = a ∧ ∀ c : ℂ, a ≠ c • q := by
  let d := q * b * q
  let a := d + star d
  let t := Complex.I • (d - star d)
  have haq : q * a = a := by
    simp only [a, d, star_mul, hq.isSelfAdjoint.star_eq, mul_add, ← mul_assoc,
      hq.isIdempotentElem.eq]
  have hta : IsSelfAdjoint t := by
    simp only [t, isSelfAdjoint_iff, star_smul, star_sub, star_star, Complex.star_def,
      Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have htq : q * t = t := by
    simp only [t, d, star_mul, hq.isSelfAdjoint.star_eq, mul_smul_comm, mul_sub, ← mul_assoc,
      hq.isIdempotentElem.eq]
  have has : IsSelfAdjoint a := by simp [a, isSelfAdjoint_iff, add_comm]
  by_cases h : ∀ c : ℂ, a ≠ c • q
  · refine ⟨a, fun M hm hb ↦ add_mem (mul_mem (mul_mem hm hb) hm)
      (star_mem (mul_mem (mul_mem hm hb) hm)), has, haq, ?_, h⟩
    simpa only [star_mul, has.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star haq
  · simp only [not_forall, not_not] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨t, ?_, hta, htq, ?_, fun s hs ↦ ?_⟩
    · intro M hm hb
      have hd : d ∈ M.toStarSubalgebra := mul_mem (mul_mem hm hb) hm
      have hsub : d - star d ∈ M.toStarSubalgebra := sub_mem hd (star_mem hd)
      exact M.toStarSubalgebra.toSubalgebra.smul_mem hsub _
    · simpa only [star_mul, hta.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star htq
    apply hb ((c - Complex.I * s) / 2)
    change d = _
    have hdt : d = (1 / 2 : ℂ) • (a - Complex.I • t) := by
      dsimp [a, t]
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_add_sub_cancel,
        ← two_smul ℂ d, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    rw [hdt, hc, hs, smul_smul, ← sub_smul, smul_smul]
    congr 1
    ring

private theorem posPart_ne_zero_of_coefficient {y : 𝓑} (hy : IsSelfAdjoint y)
    (v : H) (hv : 0 < (⟪v, y v⟫_ℂ).re) : y⁺ ≠ 0 := by
  have h : 0 ≤ (⟪v, y⁻ v⟫_ℂ).re :=
    (nonneg_iff_isPositive.mp (CFC.negPart_nonneg y)).re_inner_nonneg_right v
  intro hn
  rw [← CFC.posPart_sub_negPart y hy, hn, zero_sub, neg_apply, inner_neg_right,
    Complex.neg_re] at hv
  linarith

private theorem exists_proper_projection (M : VonNeumannAlgebra H)
    (hdiff : ∀ e, ¬ IsMinimalProjection M.toStarSubalgebra e)
    (q : 𝓑) (hqm : q ∈ M) (hq : IsStarProjection q) (hn : q ≠ 0) :
    ∃ e : 𝓑, e ∈ M ∧ IsStarProjection e ∧ e ≠ 0 ∧ e ≤ q ∧ e ≠ q := by
  have hb : ∃ b ∈ M, ∀ c : ℂ, q * b * q ≠ c • q := by
    by_contra! h
    exact hdiff q ⟨hqm, hq, hn, h⟩
  obtain ⟨b, hb, hbn⟩ := hb
  obtain ⟨a, ham, ha, hqa, haq, hns⟩ := exists_nonscalar_selfAdjoint hq hbn
  obtain ⟨u, v, hu, hv, hun, hvn, huv⟩ := exists_distinct_coefficients hq hn ha hqa haq hns
  obtain ⟨c, hc₁, hc₂⟩ := exists_between huv
  let y := a - c • q
  have hy : IsSelfAdjoint y := ha.sub ((IsSelfAdjoint.all c).smul hq.isSelfAdjoint)
  have hym : y ∈ M := M.toStarSubalgebra.sub_mem (ham M hqm hb)
    (M.toStarSubalgebra.toSubalgebra.smul_mem hqm (c : ℂ))
  have hqy : q * y = y := by dsimp [y]; rw [mul_sub, mul_smul_comm, hqa, hq.isIdempotentElem.eq]
  have hu' : (⟪u, y u⟫_ℂ).re < 0 := by
    change (⟪u, a u - c • q u⟫_ℂ).re < 0
    rw [inner_sub_right, Complex.sub_re, inner_smul_right_eq_smul, hu, re_real_smul,
      re_inner_self, hun]
    simpa using sub_neg.mpr hc₁
  have hv' : 0 < (⟪v, y v⟫_ℂ).re := by
    change 0 < (⟪v, a v - c • q v⟫_ℂ).re
    rw [inner_sub_right, Complex.sub_re, inner_smul_right_eq_smul, hv, re_real_smul,
      re_inner_self, hvn]
    simpa using sub_pos.mpr hc₂
  have hneg : y⁻ ≠ 0 := by
    rw [← CFC.posPart_neg]
    apply posPart_ne_zero_of_coefficient hy.neg u
    simpa only [neg_apply, inner_neg_right, Complex.neg_re, neg_pos] using hu'
  obtain ⟨e, hem, he, hen, hezero, heeq⟩ := exists_range_projection M y⁺ (posPart_mem M hym)
  have heqy := eq_mul_posPart_of_eq_mul hq.isSelfAdjoint hy hqy
  refine ⟨e, hem, he, hen (posPart_ne_zero_of_coefficient hy v hv'),
    (he.le_iff_mul_eq_right hq).mpr (heeq q heqy.1), ?_⟩
  rintro rfl
  exact hneg (heqy.2.symm.trans (hezero y⁻ (CFC.negPart_mul_posPart y)))

/-- Each nonzero projection in a diffuse von Neumann algebra dominates any prescribed finite
number of nonzero pairwise orthogonal projections.
`module: bounded-rank-projections-vanish.strong` -/
theorem exists_orthogonal_projections_le (M : VonNeumannAlgebra H)
    (hdiff : ∀ e, ¬ IsMinimalProjection M.toStarSubalgebra e)
    (q : 𝓑) (hqm : q ∈ M) (hq : IsStarProjection q) (hn : q ≠ 0) (N : ℕ) :
    ∃ e : Fin N → 𝓑, (∀ i, e i ∈ M ∧ IsStarProjection (e i) ∧ e i ≠ 0 ∧ e i ≤ q) ∧
      Pairwise (fun i j ↦ e i * e j = 0) := by
  induction N generalizing q with
  | zero => exact ⟨Fin.elim0, (fun i ↦ i.elim0), fun {i} ↦ i.elim0⟩
  | succ N ih =>
    obtain ⟨a, ham, ha, han, haq, hne⟩ := exists_proper_projection M hdiff q hqm hq hn
    have hsub := (ha.le_iff_sub hq).mp haq
    obtain ⟨e, he, ho⟩ := ih (q - a) (sub_mem hqm ham) hsub (sub_ne_zero.mpr hne.symm)
    have hah (i : Fin N) : a * e i = 0 := by
      rw [← (he i).2.1.le_iff_mul_eq_right hsub |>.mp (he i).2.2.2,
        ← mul_assoc, mul_sub, (ha.le_iff_mul_eq_left hq).mp haq, ha.isIdempotentElem.eq,
        sub_self, zero_mul]
    refine ⟨Fin.cons a e, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simpa only [Fin.cons_zero] using And.intro ham (And.intro ha (And.intro han haq))
      · simpa only [Fin.cons_succ] using And.intro (he i).1 (And.intro (he i).2.1
          (And.intro (he i).2.2.1 ((he i).2.2.2.trans (sub_le_self q ha.nonneg))))
    · intro i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · intro j
        refine Fin.cases ?_ (fun j _ ↦ ?_) j
        · exact fun h ↦ (h rfl).elim
        · simpa only [Fin.cons_zero, Fin.cons_succ] using hah j
      · intro j
        refine Fin.cases (fun _ ↦ ?_) (fun j h ↦ ?_) j
        · simpa only [Fin.cons_zero, Fin.cons_succ, star_mul, ha.isSelfAdjoint.star_eq,
            (he i).2.1.isSelfAdjoint.star_eq, star_zero] using congrArg star (hah i)
        · simpa only [Fin.cons_succ] using ho (fun heq ↦ h (congrArg Fin.succ heq))

/-- A positive coefficient of a self-adjoint operator gives a nonzero projection on whose range
the operator is uniformly positive.
`module: bounded-rank-projections-vanish.strong` -/
theorem exists_projection_with_coefficient_lower_bound (M : VonNeumannAlgebra H) (x : 𝓑)
    (hxm : x ∈ M) (hx : IsSelfAdjoint x) (ξ : H) (hξ : 0 < (⟪ξ, x ξ⟫_ℂ).re) :
    ∃ (δ : ℝ) (q : 𝓑), 0 < δ ∧ q ∈ M ∧ IsStarProjection q ∧ q ≠ 0 ∧
      ∀ v, q v = v → ‖v‖ = 1 → δ ≤ (⟪v, x v⟫_ℂ).re := by
  have hξn : ξ ≠ 0 := by rintro rfl; simp at hξ
  let δ := (⟪ξ, x ξ⟫_ℂ).re / (2 * ‖ξ‖ ^ 2)
  have hd : 0 < δ := by dsimp [δ]; positivity
  let y := x - δ • (1 : 𝓑)
  have hys : IsSelfAdjoint y := hx.sub ((IsSelfAdjoint.all δ).smul (IsSelfAdjoint.one 𝓑))
  have hym : y ∈ M := M.toStarSubalgebra.sub_mem hxm
    (M.toStarSubalgebra.toSubalgebra.smul_mem (one_mem M.toStarSubalgebra) (δ : ℂ))
  have hyv : 0 < (⟪ξ, y ξ⟫_ℂ).re := by
    change 0 < (⟪ξ, x ξ - δ • ξ⟫_ℂ).re
    rw [inner_sub_right, Complex.sub_re, inner_smul_right_eq_smul, re_real_smul,
      re_inner_self]
    dsimp [δ]
    have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξn
    have hn' : 0 < ‖ξ‖ := norm_pos_iff.mpr hξn
    field_simp
    nlinarith [mul_pos hξ (sq_pos_of_pos hn')]
  obtain ⟨q, hqm, hq, hqn, hz, _⟩ := exists_range_projection M y⁺ (posPart_mem M hym)
  refine ⟨δ, q, hd, hqm, hq, hqn (posPart_ne_zero_of_coefficient hys ξ hyv), fun v hv hn ↦ ?_⟩
  have h0 := DFunLike.congr_fun (hz y⁻ (CFC.negPart_mul_posPart y)) v
  change y⁻ (q v) = 0 at h0
  rw [hv] at h0
  have hplus : 0 ≤ (⟪v, y⁺ v⟫_ℂ).re :=
    (nonneg_iff_isPositive.mp (CFC.posPart_nonneg y)).re_inner_nonneg_right v
  have he : y = y⁺ - y⁻ := (CFC.posPart_sub_negPart y hys).symm
  have he' : (⟪v, y v⟫_ℂ).re = (⟪v, y⁺ v⟫_ℂ).re := by
    nth_rw 1 [he]
    rw [sub_apply, h0, sub_zero]
  change (⟪v, x v - δ • v⟫_ℂ).re = _ at he'
  rw [inner_sub_right, Complex.sub_re, inner_smul_right_eq_smul, re_real_smul,
    re_inner_self, hn] at he'
  simp at he'
  linarith

end CftAnyons
