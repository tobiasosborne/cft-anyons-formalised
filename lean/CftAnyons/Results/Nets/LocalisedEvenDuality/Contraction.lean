/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusAction
import CftAnyons.Defs.BoundedArc

/-!
# Möbius maps that shrink an arc to one of its points

Let `I` be a proper arc, `p` a point of `I` and `I₁`, `I₂` the two arcs that remain when `p` is
removed. A Möbius map takes `I` to a bounded interval of the real line and `p` to a real point `q`.
The dilations with centre `q` and ratio at most one preserve both sides of `q`, and they shrink the
interval to `q`.
-/

public section

open Filter Matrix OnePoint Set
open scoped Pointwise Topology

namespace CftAnyons

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

/-- Every point of the circle is taken to infinity by a Möbius map. -/
private theorem exists_mobius_smul_eq_infty (r : OnePoint ℝ) : ∃ m : PSL, m • r = ∞ := by
  induction r using OnePoint.rec with
  | infty => exact ⟨1, one_smul _ _⟩
  | coe r =>
    let m : SL := ⟨!![0, -1; 1, -r], by simp [Matrix.det_fin_two]⟩
    exact ⟨m, by rw [mobius_mk_smul_coe, ite_eq_left (by simp [m])]⟩

/-- If a bounded open interval without the point `q` is the union of two nonempty intervals, these
are its parts on the two sides of `q`. -/
private theorem eq_or_eq_of_union_eq {a q b : ℝ} (haq : a < q) (hqb : q < b) {S T : Set ℝ}
    (hS : IsPreconnected S) (hT : IsPreconnected T) (h : Ioo a b \ {q} = S ∪ T) :
    (S = Ioo a q ∧ T = Ioo q b) ∨ (S = Ioo q b ∧ T = Ioo a q) := by
  have hmem (x : ℝ) : (a < x ∧ x < b) ∧ x ≠ q ↔ x ∈ S ∨ x ∈ T := Set.ext_iff.mp h x
  have hside {S : Set ℝ} (hS : IsPreconnected S) (hq : q ∉ S) : S ⊆ Iio q ∨ S ⊆ Ioi q :=
    hS.subset_or_subset isOpen_Iio isOpen_Ioi
      (disjoint_left.mpr fun x (h₁ : x < q) h₂ ↦ lt_asymm h₁ h₂) fun x hx ↦
        lt_or_gt_of_ne fun h ↦ hq (h ▸ hx)
  have hqS : q ∉ S := fun hq ↦ ((hmem q).mpr (.inl hq)).2 rfl
  have hqT : q ∉ T := fun hq ↦ ((hmem q).mpr (.inr hq)).2 rfl
  obtain ⟨x, hx₁, hx₂⟩ := exists_between haq
  obtain ⟨y, hy₁, hy₂⟩ := exists_between hqb
  have hx := (hmem x).mp ⟨⟨hx₁, hx₂.trans hqb⟩, hx₂.ne⟩
  have hy := (hmem y).mp ⟨⟨haq.trans hy₁, hy₂⟩, hy₁.ne'⟩
  rcases hside hS hqS with h₁ | h₁ <;> rcases hside hT hqT with h₂ | h₂
  · exact absurd (hy.elim (h₁ ·) (h₂ ·)) (lt_asymm hy₁)
  · refine .inl ⟨Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩, Set.ext fun z ↦
      ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
    · exact ⟨((hmem z).mpr (.inl hz)).1.1, h₁ hz⟩
    · exact ((hmem z).mp ⟨⟨hz.1, hz.2.trans hqb⟩, hz.2.ne⟩).resolve_right
        fun h ↦ lt_asymm hz.2 (h₂ h)
    · exact ⟨h₂ hz, ((hmem z).mpr (.inr hz)).1.2⟩
    · exact ((hmem z).mp ⟨⟨haq.trans hz.1, hz.2⟩, hz.1.ne'⟩).resolve_left
        fun h ↦ lt_asymm hz.1 (h₁ h)
  · refine .inr ⟨Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩, Set.ext fun z ↦
      ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
    · exact ⟨h₁ hz, ((hmem z).mpr (.inl hz)).1.2⟩
    · exact ((hmem z).mp ⟨⟨haq.trans hz.1, hz.2⟩, hz.1.ne'⟩).resolve_right
        fun h ↦ lt_asymm hz.1 (h₂ h)
    · exact ⟨((hmem z).mpr (.inr hz)).1.1, h₂ hz⟩
    · exact ((hmem z).mp ⟨⟨hz.1, hz.2.trans hqb⟩, hz.2.ne⟩).resolve_left
        fun h ↦ lt_asymm hz.2 (h₁ h)
  · exact absurd (hx.elim (h₁ ·) (h₂ ·)) (lt_asymm hx₂)

/-- The dilation with centre `q` and ratio `exp (-n)`. -/
private noncomputable def dilateAt (q : ℝ) (n : ℕ) : PSL :=
  mobiusTranslate q * mobiusDilate (-n) * mobiusTranslate (-q)

/-- The dilation with centre `q` in the real chart. -/
private theorem dilateAt_smul_coe (q : ℝ) (n : ℕ) (x : ℝ) :
    dilateAt q n • (x : OnePoint ℝ) = ↑(q + Real.exp (-n) * (x - q)) := by
  simp only [dilateAt, mul_smul, mobiusTranslate_smul_coe, mobiusDilate_smul_coe]
  congr 1
  ring

/-- If the arc `I` without its point `p` is the union of the arcs `I₁` and `I₂`, there are Möbius
maps that take each of these two arcs into itself and shrink `I` to `p`. Auxiliary to
`module: localised-even-duality.additive`. -/
theorem exists_mobius_contraction {I I₁ I₂ : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I)
    (hI : (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂) :
    ∃ g : ℕ → SL, (∀ n, (g n : PSL) • I₁ ≤ I₁ ∧ (g n : PSL) • I₂ ≤ I₂) ∧
      ∀ U : Set (OnePoint ℝ), IsOpen U → p ∈ U →
        ∀ᶠ n in atTop, (((g n : PSL) • I : ProperArc) : Set (OnePoint ℝ)) ⊆ U := by
  obtain ⟨r, hr⟩ := I.property.2.2
  obtain ⟨m, hm⟩ := exists_mobius_smul_eq_infty r
  have hbdd : (m • I).IsBounded := by
    have : (∞ : OnePoint ℝ) ∈ ((m • I).compl : Set (OnePoint ℝ)) := by
      rw [← mobius_smul_compl, coe_mobius_smul_arc, ← hm]
      exact mem_image_of_mem _ (I.coe_compl ▸ hr)
    rwa [ProperArc.coe_compl, interior_compl] at this
  obtain ⟨a, b, hab, hmI⟩ := hbdd.eq_ofIoo
  have hmp : m • p ∈ (m • I : ProperArc) := by
    change m • p ∈ ((m • I : ProperArc) : Set (OnePoint ℝ))
    rw [coe_mobius_smul_arc]
    exact mem_image_of_mem _ hp
  obtain ⟨q, ⟨haq, hqb⟩, hq⟩ : m • p ∈ ((↑) : ℝ → OnePoint ℝ) '' Ioo a b := by
    rwa [hmI, ← SetLike.mem_coe, ProperArc.coe_ofIoo] at hmp
  -- In the chart the arc `I₁` or `I₂` is an interval of real numbers.
  have hsub {J : ProperArc} (hJ : J ≤ I) :
      ∃ S : Set ℝ, IsPreconnected S ∧ ((m • J : ProperArc) : Set (OnePoint ℝ)) = (↑) '' S := by
    obtain ⟨a', b', hab', h⟩ := ProperArc.IsBounded.eq_ofIoo (I := m • J)
      fun h ↦ hbdd (closure_mono (mobius_smul_mono m hJ) h)
    exact ⟨Ioo a' b', isPreconnected_Ioo, by rw [h, ProperArc.coe_ofIoo]⟩
  have h₁ : I₁ ≤ I := fun x hx ↦ (hI.symm.subset (.inl hx)).1
  have h₂ : I₂ ≤ I := fun x hx ↦ (hI.symm.subset (.inr hx)).1
  obtain ⟨S₁, hS₁, hmS₁⟩ := hsub h₁
  obtain ⟨S₂, hS₂, hmS₂⟩ := hsub h₂
  have hS : Ioo a b \ {q} = S₁ ∪ S₂ := by
    apply OnePoint.coe_injective.image_injective
    rw [image_union, ← hmS₁, ← hmS₂, coe_mobius_smul_arc, coe_mobius_smul_arc, ← image_union, ← hI,
      image_sdiff OnePoint.coe_injective, image_sdiff (MulAction.injective m), image_singleton,
      image_singleton, hq, ← ProperArc.coe_ofIoo a b hab, ← hmI, coe_mobius_smul_arc]
  -- The dilations preserve both sides.
  have hexp₀ (n : ℕ) : 0 < Real.exp (-n) := Real.exp_pos _
  have hexp₁ (n : ℕ) : Real.exp (-n) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  have hd (n : ℕ) : (∀ x ∈ Ioo a q, q + Real.exp (-n) * (x - q) ∈ Ioo a q) ∧
      ∀ x ∈ Ioo q b, q + Real.exp (-n) * (x - q) ∈ Ioo q b := by
    refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨?_, ?_⟩⟩ <;>
      nlinarith [hexp₀ n, hexp₁ n, hx.1, hx.2]
  have hdS (n : ℕ) : (∀ x ∈ S₁, q + Real.exp (-n) * (x - q) ∈ S₁) ∧
      ∀ x ∈ S₂, q + Real.exp (-n) * (x - q) ∈ S₂ := by
    rcases eq_or_eq_of_union_eq haq hqb hS₁ hS₂ hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd n
    · exact (hd n).symm
  choose g hg using fun n ↦ QuotientGroup.mk_surjective (m⁻¹ * dilateAt q n * m)
  have hgn (n : ℕ) (x : OnePoint ℝ) :
      m • (g n : PSL) • x = dilateAt q n • m • x := by
    rw [show (g n : PSL) = m⁻¹ * dilateAt q n * m from hg n, mul_smul, mul_smul, smul_inv_smul]
  have hle {J : ProperArc} {S : Set ℝ} (hJ : ((m • J : ProperArc) : Set (OnePoint ℝ)) = (↑) '' S)
      (n : ℕ) (hSn : ∀ x ∈ S, q + Real.exp (-n) * (x - q) ∈ S) : (g n : PSL) • J ≤ J := by
    rw [coe_mobius_smul_arc] at hJ
    change (((g n : PSL) • J : ProperArc) : Set (OnePoint ℝ)) ⊆ J
    rw [coe_mobius_smul_arc]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, htx⟩ := hJ.subset (mem_image_of_mem _ hx)
    obtain ⟨y, hy, hyt⟩ := hJ.symm.subset (mem_image_of_mem _ (hSn t ht))
    have : (g n : PSL) • x = y := MulAction.injective m <| by
      change m • (g n : PSL) • x = m • y
      rw [hgn, ← htx, dilateAt_smul_coe]
      exact hyt.symm
    change (g n : PSL) • x ∈ (J : Set (OnePoint ℝ))
    rwa [this]
  refine ⟨g, fun n ↦ ⟨hle hmS₁ n (hdS n).1, hle hmS₂ n (hdS n).2⟩, fun U hU hpU ↦ ?_⟩
  -- The dilations shrink the interval to `q`.
  have hV : IsOpen {t : ℝ | m⁻¹ • (t : OnePoint ℝ) ∈ U} :=
    hU.preimage ((continuous_mobius_smul m⁻¹).comp OnePoint.continuous_coe)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV q (by
    change m⁻¹ • (q : OnePoint ℝ) ∈ U
    rwa [hq, inv_smul_smul])
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-n) * (b - a)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).mul_const (b - a)
    simpa [Function.comp_def] using this
  filter_upwards [hlim.eventually_lt_const hδ] with n hn
  rw [coe_mobius_smul_arc]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht, htx⟩ : m • x ∈ ((↑) : ℝ → OnePoint ℝ) '' Ioo a b := by
    rw [← ProperArc.coe_ofIoo a b hab, ← hmI, coe_mobius_smul_arc]
    exact mem_image_of_mem _ hx
  have hmem : q + Real.exp (-n) * (t - q) ∈ Metric.ball q δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (hexp₀ n)]
    refine (mul_le_mul_of_nonneg_left ?_ (hexp₀ n).le).trans_lt hn
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := hball hmem
  change m⁻¹ • ((q + Real.exp (-n) * (t - q) : ℝ) : OnePoint ℝ) ∈ U at this
  rwa [← dilateAt_smul_coe, htx, ← hgn, inv_smul_smul] at this

end CftAnyons
