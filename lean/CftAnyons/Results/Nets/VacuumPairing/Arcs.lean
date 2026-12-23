/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
import CftAnyons.Results.Nets.MobiusGenerators

/-! # An arc compactly inside another one as the image under two squeezing maps

Part of module `vacuum-pairing`. The squeezing map with parameters `c, l > 0` sends the positive
half-line `P` onto `(c, c + l)`. If `J` is compactly inside `I = g • P`, then `J = (g * k) • P`
for a product `k` of two squeezing maps. -/

@[expose] public section

open Matrix OnePoint Set

namespace CftAnyons

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

/-- The half turn is `x ↦ -1 / x` away from zero. -/
private theorem mobiusRot_pi_smul_coe {x : ℝ} (hx : x ≠ 0) :
    mobiusRot Real.pi • (x : OnePoint ℝ) = ↑(-x⁻¹) := by
  obtain ⟨r, hr, hm⟩ := mobiusRot_matrix Real.pi
  rw [← hr, mobius_mk_smul_coe]
  simp [hm, hx, div_neg]

private theorem mobiusRot_neg_pi : mobiusRot (-Real.pi) = mobiusRot Real.pi := by
  rw [← mobiusRot_periodic (-Real.pi)]
  ring_nf

/-- On the positive half-line the squeezing map is `x ↦ c + l x / (l + x)`. -/
private theorem squeeze_smul_coe (c : ℝ) {l x : ℝ} (hl : 0 < l) (hx : 0 < x) :
    (mobiusTranslate c * (mobiusRot Real.pi * mobiusTranslate (-l⁻¹) * mobiusRot (-Real.pi))) •
      (x : OnePoint ℝ) = ↑(c + l * x / (l + x)) := by
  have h : -x⁻¹ + -l⁻¹ ≠ 0 := by
    have := inv_pos.2 hx
    have := inv_pos.2 hl
    linarith
  rw [mobiusRot_neg_pi]
  simp only [mul_smul, mobiusRot_pi_smul_coe hx.ne', mobiusTranslate_smul_coe,
    mobiusRot_pi_smul_coe h, OnePoint.coe_eq_coe]
  have : l + x ≠ 0 := (add_pos hl hx).ne'
  have h2 : -x⁻¹ + -l⁻¹ = -((l + x) / (l * x)) := by
    field_simp
    ring
  rw [h2, inv_neg, neg_neg, inv_div, add_comm]

/-- The squeezing map with parameters `c, l` sends the positive half-line onto `(c, c + l)`. -/
private theorem squeeze_smul_positiveHalfLine (c : ℝ) {l : ℝ} (hl : 0 < l) :
    (mobiusTranslate c * (mobiusRot Real.pi * mobiusTranslate (-l⁻¹) * mobiusRot (-Real.pi))) •
      ProperArc.positiveHalfLine = ProperArc.ofIoo c (c + l) (lt_add_of_pos_right c hl) := by
  apply ProperArc.ext
  rw [coe_mobius_smul_arc, ProperArc.coe_positiveHalfLine, ProperArc.coe_ofIoo, image_image,
    image_congr fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ squeeze_smul_coe c hl hx,
    ← image_image (fun y : ℝ ↦ (y : OnePoint ℝ))]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : 0 < x := hx
    refine ⟨lt_add_of_pos_right c (by positivity), add_lt_add_right ?_ c⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rintro ⟨h1, h2⟩
    have hy : 0 < c + l - y := sub_pos.2 h2
    refine ⟨l * (y - c) / (c + l - y), div_pos (mul_pos hl (sub_pos.2 h1)) hy, ?_⟩
    have h3 : l + l * (y - c) / (c + l - y) = l ^ 2 / (c + l - y) := by
      field_simp
      ring
    simp only [h3]
    field_simp
    ring

/-- The squeezing map is increasing, so it sends `(u, v)` onto the interval between the images. -/
private theorem squeeze_smul_ofIoo {c l u v a b : ℝ} (hl : 0 < l) (hu : 0 < u) (huv : u < v)
    (hab : a < b) (ha : c + l * u / (l + u) = a) (hb : c + l * v / (l + v) = b) :
    (mobiusTranslate c * (mobiusRot Real.pi * mobiusTranslate (-l⁻¹) * mobiusRot (-Real.pi))) •
      ProperArc.ofIoo u v huv = ProperArc.ofIoo a b hab := by
  have hmono : StrictMonoOn (fun x ↦ c + l * x / (l + x)) (Icc u v) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hu.trans_le hx.1
    have hy0 : 0 < y := hx0.trans hxy
    refine add_lt_add_right ?_ c
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos hl hl) (sub_pos.2 hxy)]
  have hcont : ContinuousOn (fun x ↦ c + l * x / (l + x)) (Icc u v) :=
    continuousOn_const.add <| (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add continuousOn_id) fun x hx ↦ (add_pos hl (hu.trans_le hx.1)).ne'
  apply ProperArc.ext
  rw [coe_mobius_smul_arc, ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, image_image,
    image_congr fun x (hx : x ∈ Ioo u v) ↦ squeeze_smul_coe c hl (hu.trans hx.1),
    ← image_image (fun y : ℝ ↦ (y : OnePoint ℝ))]
  congr 1
  subst ha hb
  refine Subset.antisymm ?_ (intermediate_value_Ioo huv.le hcont)
  rintro _ ⟨x, hx, rfl⟩
  have hx' := Ioo_subset_Icc_self hx
  exact ⟨hmono (left_mem_Icc.2 huv.le) hx' hx.1, hmono hx' (right_mem_Icc.2 huv.le) hx.2⟩

/-- Möbius transformations preserve compact inclusion. -/
private theorem compactlyInside_smul {J I : ProperArc} (h : J.CompactlyInside I) (g : PSL) :
    (g • J).CompactlyInside (g • I) := by
  rw [ProperArc.CompactlyInside, coe_mobius_smul_arc, coe_mobius_smul_arc]
  have := (Homeomorph.smul (α := OnePoint ℝ) g).image_closure (J : Set (OnePoint ℝ))
  exact this.symm.trans_subset (image_mono h)

/-- An arc compactly inside the positive half-line is an interval `(c, d)` with `0 < c`. -/
private theorem exists_eq_ofIoo {K : ProperArc}
    (h : K.CompactlyInside ProperArc.positiveHalfLine) :
    ∃ (c d : ℝ) (hcd : c < d), 0 < c ∧ K = ProperArc.ofIoo c d hcd := by
  rw [ProperArc.CompactlyInside, ProperArc.coe_positiveHalfLine] at h
  have hinf : ∞ ∈ interior ((K : Set (OnePoint ℝ))ᶜ) := by
    rw [interior_compl, mem_compl_iff]
    intro hm
    obtain ⟨x, -, hx⟩ := h hm
    exact OnePoint.coe_ne_infty x hx
  obtain ⟨c, d, hcd, rfl⟩ := K.eq_ofIoo_of_infty_mem_interior_compl hinf
  rw [ProperArc.coe_ofIoo, ProperArc.closure_image_coe_Ioo hcd,
    image_subset_image_iff OnePoint.coe_injective] at h
  exact ⟨c, d, hcd, h (left_mem_Icc.2 hcd.le), rfl⟩

/-- If `J` is compactly inside `I`, then `I` is the image of the positive half-line under some `g`,
and `J` is its image under `g * k` for a product `k` of two squeezing maps. -/
theorem exists_mobius_smul_eq_of_compactlyInside {J I : ProperArc} (hJI : J.CompactlyInside I) :
    ∃ (g : PSL) (c₁ l₁ c₂ l₂ : ℝ), 0 < c₁ ∧ 0 < l₁ ∧ 0 < c₂ ∧ 0 < l₂ ∧
      g • ProperArc.positiveHalfLine = I ∧
      (g * (mobiusTranslate c₁ *
          (mobiusRot Real.pi * mobiusTranslate (-l₁⁻¹) * mobiusRot (-Real.pi)) *
        (mobiusTranslate c₂ *
          (mobiusRot Real.pi * mobiusTranslate (-l₂⁻¹) * mobiusRot (-Real.pi))))) •
        ProperArc.positiveHalfLine = J := by
  obtain ⟨g, rfl⟩ := exists_mobius_smul_positiveHalfLine I
  have hK := compactlyInside_smul hJI g⁻¹
  rw [inv_smul_smul] at hK
  obtain ⟨c, d, hcd, hc, hJ⟩ := exists_eq_ofIoo hK
  have hd : 0 < d := hc.trans hcd
  have hdc : 0 < 2 * d - c := by linarith
  have hu : 0 < c * d / (2 * d - c) := by positivity
  have huv : c * d / (2 * d - c) < d * (2 * d - c) / c := by
    rw [div_lt_div_iff₀ hdc hc]
    nlinarith [mul_pos hd (mul_pos (sub_pos.2 hcd) hd)]
  refine ⟨g, c / 2, d, c * d / (2 * d - c), d * (2 * d - c) / c - c * d / (2 * d - c), half_pos hc,
    hd, hu, sub_pos.2 huv, rfl, ?_⟩
  rw [mul_smul, mul_smul, squeeze_smul_positiveHalfLine _ (sub_pos.2 huv), smul_eq_iff_eq_inv_smul,
    hJ]
  have he : ProperArc.ofIoo (c * d / (2 * d - c))
      (c * d / (2 * d - c) + (d * (2 * d - c) / c - c * d / (2 * d - c)))
      (lt_add_of_pos_right _ (sub_pos.2 huv)) =
        ProperArc.ofIoo (c * d / (2 * d - c)) (d * (2 * d - c) / c) huv := by
    congr 1
    ring
  rw [he]
  have hdc0 := hdc.ne'
  refine squeeze_smul_ofIoo hd hu huv hcd ?_ ?_
  · have : d + c * d / (2 * d - c) = 2 * d ^ 2 / (2 * d - c) := by
      rw [eq_div_iff hdc0, add_mul, div_mul_cancel₀ _ hdc0]
      ring
    rw [this, ← mul_div_assoc, div_div_div_cancel_right₀ hdc0]
    field_simp
    ring
  · have : d + d * (2 * d - c) / c = 2 * d ^ 2 / c := by
      field_simp
      ring
    rw [this]
    field_simp
    ring

/-- If `g * k` sends the positive half-line into its image under `g`, then the conjugates of `k` by
the dilations send the positive half-line into itself. -/
theorem dilate_mul_mul_dilate_smul_le {g k : PSL}
    (h : (g * k) • ProperArc.positiveHalfLine ≤ g • ProperArc.positiveHalfLine) (t : ℝ) :
    (mobiusDilate t * k * mobiusDilate (-t)) • ProperArc.positiveHalfLine ≤
      ProperArc.positiveHalfLine := by
  have hk : k • ProperArc.positiveHalfLine ≤ ProperArc.positiveHalfLine := by
    simpa [mul_smul] using mobius_smul_mono g⁻¹ h
  rw [mul_smul, mobiusDilate_smul_positiveHalfLine, mul_smul]
  exact (mobius_smul_mono _ hk).trans_eq (mobiusDilate_smul_positiveHalfLine t)

end CftAnyons
