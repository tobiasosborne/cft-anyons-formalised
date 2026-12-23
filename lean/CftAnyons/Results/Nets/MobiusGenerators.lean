/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet

/-!
# Translations generate the Möbius group, which acts transitively on proper arcs

Module `mobius-generators`. The translations `x ↦ x + a` and their conjugates by the half turn
`x ↦ -1 / x`, which are the maps `x ↦ x / (1 - a x)`, generate the Möbius group. Every proper arc is
the image of the positive half-line. For `a ≥ 0` the maps `x ↦ x + a` and `x ↦ x / (1 + a x)` send
the positive half-line into itself, the dilations preserve it, and the half turn sends it to its
complement.
-/

@[expose] public section

open Matrix OnePoint

namespace CftAnyons

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

private theorem mobiusRot_neg_pi : mobiusRot (-Real.pi) = mobiusRot Real.pi := by
  rw [← mobiusRot_periodic (-Real.pi)]
  ring_nf

private theorem mobiusRot_neg (θ : ℝ) : mobiusRot (-θ) = (mobiusRot θ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← mobiusRot_add, neg_add_cancel]
  simpa only [zero_add, mobiusRot_two_pi] using (mobiusRot_periodic 0).symm

private theorem exists_halfTurn_matrix : ∃ r : SL, (r : PSL) = mobiusRot Real.pi ∧
    (r : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -1, 0] := by
  obtain ⟨r, hr, hm⟩ := mobiusRot_matrix Real.pi
  exact ⟨r, hr, by simpa using hm⟩

/-- The half turn sends zero to infinity. -/
private theorem mobiusRot_pi_smul_zero : mobiusRot Real.pi • ((0 : ℝ) : OnePoint ℝ) = ∞ := by
  obtain ⟨r, hr, hm⟩ := exists_halfTurn_matrix
  rw [← hr, mobius_mk_smul_coe]
  simp [hm]

/-- Away from zero the half turn is `x ↦ -1 / x`. -/
private theorem mobiusRot_pi_smul_coe {x : ℝ} (hx : x ≠ 0) :
    mobiusRot Real.pi • (x : OnePoint ℝ) = ↑(-x⁻¹) := by
  obtain ⟨r, hr, hm⟩ := exists_halfTurn_matrix
  rw [← hr, mobius_mk_smul_coe]
  simp [hm, hx, div_neg]

/-- Some Möbius transformation sends a given point to infinity. -/
private theorem exists_mobius_smul_eq_infty (p : OnePoint ℝ) : ∃ g : PSL, g • p = ∞ := by
  induction p using OnePoint.rec with
  | infty => exact ⟨1, one_smul _ _⟩
  | coe x =>
    exact ⟨mobiusRot Real.pi * mobiusTranslate (-x), by simp [mul_smul, mobiusRot_pi_smul_zero]⟩

/-- For `a < b` the map `x ↦ a + (b - a) x / (x + 1)` sends the positive half-line onto `(a, b)`. -/
private theorem exists_mobius_smul_positiveHalfLine_eq_ofIoo {a b : ℝ} (h : a < b) :
    ∃ g : PSL, g • ProperArc.positiveHalfLine = ProperArc.ofIoo a b h := by
  have hd : 0 < b - a := sub_pos.mpr h
  refine ⟨mobiusTranslate b * mobiusDilate (Real.log (b - a)) * mobiusRot Real.pi *
    mobiusTranslate 1, ProperArc.ext ?_⟩
  have hg : ∀ x ∈ Set.Ioi (0 : ℝ),
      (mobiusTranslate b * mobiusDilate (Real.log (b - a)) * mobiusRot Real.pi *
        mobiusTranslate 1) • (x : OnePoint ℝ) = ↑(b - (b - a) / (x + 1)) := by
    intro x hx
    have hx' : x + 1 ≠ 0 := (add_pos hx one_pos).ne'
    simp only [mul_smul, mobiusTranslate_smul_coe, mobiusRot_pi_smul_coe hx',
      mobiusDilate_smul_coe, Real.exp_log hd, OnePoint.coe_eq_coe]
    ring
  rw [coe_mobius_smul_arc, ProperArc.coe_positiveHalfLine, ProperArc.coe_ofIoo, Set.image_image,
    Set.image_congr hg, ← Set.image_image (fun y : ℝ ↦ (y : OnePoint ℝ))]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : 0 < x := hx
    have h1 : (b - a) / (x + 1) < b - a := div_lt_self hd (by linarith)
    have h2 : 0 < (b - a) / (x + 1) := by positivity
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hay, hyb⟩
    have hy : 0 < b - y := sub_pos.mpr hyb
    refine ⟨(y - a) / (b - y), div_pos (sub_pos.mpr hay) hy, ?_⟩
    have hs : (y - a) / (b - y) + 1 = (b - a) / (b - y) := by
      field_simp
      ring
    simp only [hs, div_div_cancel₀ hd.ne', sub_sub_cancel]

/-- The Möbius group acts transitively on proper arcs. `module: mobius-generators.transitive` -/
theorem exists_mobius_smul_positiveHalfLine (I : ProperArc) :
    ∃ g : PSL, g • ProperArc.positiveHalfLine = I := by
  obtain ⟨p, hp⟩ := I.property.2.2
  obtain ⟨g, hg⟩ := exists_mobius_smul_eq_infty p
  have hinfty : ∞ ∈ interior (((g • I : ProperArc) : Set (OnePoint ℝ))ᶜ) := by
    rw [← ProperArc.coe_compl, ← mobius_smul_compl, coe_mobius_smul_arc, ProperArc.coe_compl]
    exact ⟨p, hp, hg⟩
  obtain ⟨a, b, hab, h⟩ := (g • I).eq_ofIoo_of_infty_mem_interior_compl hinfty
  obtain ⟨k, hk⟩ := exists_mobius_smul_positiveHalfLine_eq_ofIoo hab
  exact ⟨g⁻¹ * k, by rw [mul_smul, hk, ← h, inv_smul_smul]⟩

/-- The translations and their conjugates by the half turn generate the Möbius group.
`module: mobius-generators.generate` -/
theorem subgroup_eq_top_of_mobiusTranslate_mem {G : Subgroup PSL}
    (h : ∀ a : ℝ, mobiusTranslate a ∈ G)
    (h' : ∀ a : ℝ, mobiusRot Real.pi * mobiusTranslate a * mobiusRot (-Real.pi) ∈ G) : G = ⊤ := by
  obtain ⟨r, hr, hm⟩ := exists_halfTurn_matrix
  have key (A : SL) : (A : PSL) ∈ G := by
    refine Matrix.SL2.transvection_induction (fun A ↦ (A : PSL) ∈ G) (fun i j hij c ↦ ?_)
      (fun A B hA hB ↦ mul_mem hA hB) A
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    · convert h c using 1
      refine congrArg _ (Subtype.ext ?_)
      ext k l
      fin_cases k <;> fin_cases l <;> simp [SpecialLinearGroup.transvection_coe]
    · convert h' (-c) using 1
      rw [mobiusRot_neg, eq_mul_inv_iff_mul_eq, ← hr]
      refine congrArg _ (Subtype.ext ?_)
      ext k l
      fin_cases k <;> fin_cases l <;>
        simp [SpecialLinearGroup.transvection_coe, hm, Matrix.mul_apply, Fin.sum_univ_two]
  refine (Subgroup.eq_top_iff' G).mpr fun g ↦ ?_
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  exact key A

/-- The half turn sends the positive half-line to its complement.
`module: mobius-generators.half_turn` -/
theorem mobiusRot_pi_smul_positiveHalfLine :
    mobiusRot Real.pi • ProperArc.positiveHalfLine = ProperArc.positiveHalfLine.compl := by
  apply ProperArc.ext
  have hc := coe_compl_mobiusTranslate_smul_positiveHalfLine 0
  rw [mobiusTranslate_zero, one_smul] at hc
  rw [hc, coe_mobius_smul_arc, ProperArc.coe_positiveHalfLine, Set.image_image,
    Set.image_congr fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ mobiusRot_pi_smul_coe (ne_of_gt hx),
    ← Set.image_image (fun y : ℝ ↦ (y : OnePoint ℝ))]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact neg_lt_zero.mpr (inv_pos.mpr hx)
  · intro hy
    exact ⟨-y⁻¹, neg_pos.mpr (inv_lt_zero.mpr hy), by simp [inv_neg]⟩

/-- Dilations preserve the positive half-line. `module: mobius-generators.dilate` -/
theorem mobiusDilate_smul_positiveHalfLine (s : ℝ) :
    mobiusDilate s • ProperArc.positiveHalfLine = ProperArc.positiveHalfLine := by
  apply ProperArc.ext
  rw [coe_mobius_smul_arc, ProperArc.coe_positiveHalfLine, Set.image_image]
  simp only [mobiusDilate_smul_coe]
  rw [← Set.image_image (fun y : ℝ ↦ (y : OnePoint ℝ)), Set.image_mul_left_Ioi (Real.exp_pos s),
    mul_zero]

/-- Conjugation by the half turn inverts dilations. `module: mobius-generators.dilate_half_turn` -/
theorem mobiusDilate_mul_mobiusRot_pi (s : ℝ) :
    mobiusDilate s * mobiusRot Real.pi = mobiusRot Real.pi * mobiusDilate (-s) := by
  obtain ⟨r, hr, hm⟩ := exists_halfTurn_matrix
  rw [← hr]
  refine congrArg _ (Subtype.ext ?_)
  ext k l
  fin_cases k <;> fin_cases l <;> simp [hm, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

/-- Translations to the right send the positive half-line into itself.
`module: mobius-generators.translate_le` -/
theorem mobiusTranslate_smul_positiveHalfLine_le {a : ℝ} (ha : 0 ≤ a) :
    mobiusTranslate a • ProperArc.positiveHalfLine ≤ ProperArc.positiveHalfLine := by
  rw [← SetLike.coe_subset_coe, coe_mobiusTranslate_smul_positiveHalfLine,
    ProperArc.coe_positiveHalfLine]
  exact Set.image_mono (Set.Ioi_subset_Ioi ha)

/-- The maps `x ↦ x / (1 + a x)` with `a ≥ 0` send the positive half-line into itself.
`module: mobius-generators.conj_translate_le` -/
theorem conj_mobiusTranslate_smul_positiveHalfLine_le {a : ℝ} (ha : 0 ≤ a) :
    (mobiusRot Real.pi * mobiusTranslate (-a) * mobiusRot (-Real.pi)) •
      ProperArc.positiveHalfLine ≤ ProperArc.positiveHalfLine := by
  have hc : mobiusTranslate (-a) • ProperArc.positiveHalfLine.compl ≤
      ProperArc.positiveHalfLine.compl := by
    have h0 := coe_compl_mobiusTranslate_smul_positiveHalfLine 0
    rw [mobiusTranslate_zero, one_smul] at h0
    rw [← SetLike.coe_subset_coe, mobius_smul_compl,
      coe_compl_mobiusTranslate_smul_positiveHalfLine, h0]
    exact Set.image_mono (Set.Iio_subset_Iio (neg_nonpos.mpr ha))
  rw [mul_smul, mul_smul, mobiusRot_neg_pi, mobiusRot_pi_smul_positiveHalfLine]
  refine (mobius_smul_mono (mobiusRot Real.pi) hc).trans_eq ?_
  beta_reduce
  rw [mobius_smul_compl, mobiusRot_pi_smul_positiveHalfLine, ProperArc.compl_compl]

end CftAnyons
