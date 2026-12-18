/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.IntegerPeriod
public import CftAnyons.Results.Modes.BankLayout
public import CftAnyons.Results.Modes.RatioBankLine

/-! # Slot classification, real offsets, and the unitary entry bound

Every site on the line is the site of a coarse slot or of a detail slot, the
offsets of `bank-layout.offsets` in real form, and every line kernel entry has
modulus at most `1` by `ratio-bank-line.unitary`. Steps `⟨1⟩12`, `⟨1⟩17` and
`⟨1⟩19` of the Lamport proof of `ratio-bank-decay`.
`module: ratio-bank-decay.decay` -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons.RatioBank

variable (d : RatioBank)

/-- Every site is the site of a coarse slot or of a slot of one of the two
detail rings. Step `⟨1⟩12` of the Lamport proof of `ratio-bank-decay`.
`module: ratio-bank-decay.decay` -/
theorem exists_slot_site (z : ℤ) :
    (∃ x : ℤ, z = bankCoarseSite d.a d.b x) ∨
      (∃ (δ : Fin 2) (u : ℤ), z = bankDetailSite d.a d.b δ u) := by
  have hbpos : (0 : ℤ) < 4 * d.b := by exact_mod_cast NeZero.pos (4 * d.b)
  let r : Fin (4 * d.b) := ⟨(z % (4 * d.b)).toNat, by
    have ht := Int.emod_lt_of_pos z hbpos
    omega⟩
  let m : ℤ := z / (4 * d.b)
  have hz : z = (r : ℕ) + 4 * (d.b : ℤ) * m := by
    have h1 : z = (((z % (4 * d.b)).toNat : ℕ) : ℤ) + ((4 * d.b : ℕ) : ℤ) * (z / (4 * d.b)) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hbpos.ne')]
      exact (Int.emod_add_mul_ediv z _).symm
    rw [h1]
    push_cast
    ring
  obtain ⟨s, hs⟩ := (bankLayout_bijective d.a d.b d.one_le_a d.a_lt_b).2 r
  have hr' : ((r : ℕ) : ℤ) =
      ((bankLayout d.a d.b d.one_le_a d.a_lt_b s : ℕ) : ℤ) := by
    rw [hs]
  rcases s with (u | u | u)
  · left
    refine ⟨(u : ℕ) + 4 * (d.a : ℤ) * m, ?_⟩
    rw [hz, hr', bankLayout_inl d.one_le_a d.a_lt_b u]
    exact (bankCoarseSite_add_period (a := d.a) (b := d.b) d.one_le_a
      ((u : ℕ) : ℤ) m).symm
  · right
    refine ⟨0, (u : ℕ) + 2 * ((d.b : ℤ) - d.a) * m, ?_⟩
    rw [hz, hr', bankLayout_inr_inl d.one_le_a d.a_lt_b u]
    exact (bankDetailSite_add_period (a := d.a) (b := d.b) d.a_lt_b 0
      ((u : ℕ) : ℤ) m).symm
  · right
    refine ⟨1, (u : ℕ) + 2 * ((d.b : ℤ) - d.a) * m, ?_⟩
    rw [hz, hr', bankLayout_inr_inr d.one_le_a d.a_lt_b u]
    exact (bankDetailSite_add_period (a := d.a) (b := d.b) d.a_lt_b 1
      ((u : ℕ) : ℤ) m).symm

/-- The coarse offset of `bank-layout.offsets` in real form: the site of a
coarse slot differs from its scaled position by at least `-3 (Cr - 1)` and by
less than `4`. `module: ratio-bank-decay.decay` -/
theorem coarseSite_sub_bounds {Cr : ℝ} (hr : (d.b : ℝ) / d.a ≤ Cr) (x : ℤ) :
    -3 * (Cr - 1) ≤ (bankCoarseSite d.a d.b x : ℝ) - (4 * (d.b : ℝ)) * (x : ℝ) / (4 * (d.a : ℝ)) ∧
      (bankCoarseSite d.a d.b x : ℝ) - (4 * (d.b : ℝ)) * (x : ℝ) / (4 * (d.a : ℝ)) < 4 := by
  obtain ⟨h1, h2, -⟩ := (bankLayout_offsets d.a d.b d.one_le_a d.a_lt_b).2.2.1
    ((d.b : ℚ) / d.a) le_rfl x
  have h1r : -3 * ((d.b : ℝ) / d.a - 1) ≤
      (bankCoarseSite d.a d.b x : ℝ) - (4 * (d.b : ℝ)) * (x : ℝ) / (4 * (d.a : ℝ)) := by
    have h := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at h
    exact h
  have h2r : (bankCoarseSite d.a d.b x : ℝ) - (4 * (d.b : ℝ)) * (x : ℝ) / (4 * (d.a : ℝ)) < 4 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr h2
    push_cast at h
    exact h
  exact ⟨by linarith, h2r⟩

/-- The detail offset of `bank-layout.offsets` in real form.
`module: ratio-bank-decay.decay` -/
theorem detailSite_sub_abs_le {δ : ℝ} (hδ : 0 < δ)
    (hr : 1 + δ ≤ (d.b : ℝ) / d.a) (ε : Fin 2) (u : ℤ) :
    |(bankDetailSite d.a d.b ε u : ℝ) - (4 * (d.b : ℝ)) * (u : ℝ) / (2 * (d.shift : ℝ))| ≤
      6 + 2 * (1 + δ) / δ := by
  have ha : (0 : ℚ) < d.a := by exact_mod_cast NeZero.pos d.a
  have hδq : (0 : ℚ) < (d.b : ℚ) / d.a - 1 := by
    rw [sub_pos, lt_div_iff₀ ha]
    simpa using (show (d.a : ℚ) < d.b by exact_mod_cast d.a_lt_b)
  have hq := (bankLayout_offsets d.a d.b d.one_le_a d.a_lt_b).2.2.2
    ((d.b : ℚ) / d.a - 1) hδq (by rw [add_sub_cancel]) ε u
  have hqr : |(bankDetailSite d.a d.b ε u : ℝ) - (4 * (d.b : ℝ)) * (u : ℝ) / (2 * (d.shift : ℝ))| ≤
      6 + 2 * ((d.b : ℝ) / d.a) / ((d.b : ℝ) / d.a - 1) := by
    have he : (1 : ℚ) + ((d.b : ℚ) / d.a - 1) = (d.b : ℚ) / d.a := by ring
    rw [he] at hq
    rw [d.cast_shift]
    have h := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at h
    exact h
  apply hqr.trans
  have hr1 : (0 : ℝ) < (d.b : ℝ) / d.a - 1 := by linarith
  have hdiv : ((d.b : ℝ) / d.a) / ((d.b : ℝ) / d.a - 1) ≤ (1 + δ) / δ := by
    rw [div_le_div_iff₀ hr1 hδ]
    have haR : (0 : ℝ) < d.a := by exact_mod_cast NeZero.pos d.a
    have hratio : (d.b : ℝ) / d.a * δ ≤ (1 + δ) * ((d.b : ℝ) / d.a - 1) := by
      nlinarith [hr, hδ, haR]
    exact hratio
  have hmono : 2 * (((d.b : ℝ) / d.a) / ((d.b : ℝ) / d.a - 1)) ≤
      2 * ((1 + δ) / δ) := by linarith [hdiv]
  calc (6 : ℝ) + 2 * ((d.b : ℝ) / d.a) / ((d.b : ℝ) / d.a - 1)
      = 6 + 2 * (((d.b : ℝ) / d.a) / ((d.b : ℝ) / d.a - 1)) := by ring
    _ ≤ 6 + 2 * ((1 + δ) / δ) := by linarith [hmono]
    _ = 6 + 2 * (1 + δ) / δ := by ring

/-- Every entry of the line kernel has modulus at most `1`, since the kernel
is the matrix of a unitary. Step `⟨1⟩17` of the Lamport proof of
`ratio-bank-decay`. `module: ratio-bank-decay.decay` -/
theorem norm_lineKernel_le_one (hG : Measurable d.G) (y z : ℤ) :
    ‖lineKernel d y z‖ ≤ 1 := by
  obtain ⟨Q, hQ, -⟩ := d.lineUnitary hG
  rw [← hQ y z]
  refine le_trans (norm_inner_le_norm _ _) ?_
  rw [Unitary.norm_map Q]
  simp [lp.norm_single]

/-- On the ratio range, `b / D ≤ (1 + δ) / δ`. Step `⟨1⟩3` of the Lamport
proof of `ratio-bank-decay`. `module: ratio-bank-decay.decay` -/
theorem b_div_shift_le {δ : ℝ} (hδ : 0 < δ) (hr : 1 + δ ≤ (d.b : ℝ) / d.a) :
    (d.b : ℝ) / d.shift ≤ (1 + δ) / δ := by
  have ha : (0 : ℝ) < d.a := by exact_mod_cast NeZero.pos d.a
  have hb : (0 : ℝ) < d.b := by exact_mod_cast NeZero.pos d.b
  have hD : (0 : ℝ) < d.shift := by exact_mod_cast NeZero.pos d.shift
  have hab : (1 + δ) * (d.a : ℝ) ≤ d.b := by
    have h := (le_div_iff₀ ha).mp hr
    linarith
  rw [div_le_div_iff₀ hD hδ, d.cast_shift]
  nlinarith [hab, hb, hδ]

/-- On the ratio range, `h / M ≥ δ / (16 * Cr * (1 + δ))`, since
`h / M = u (1 - u) / 16` for `u = a / b`. Step `⟨1⟩3` of the Lamport proof of
`ratio-bank-decay`. `module: ratio-bank-decay.decay` -/
theorem width_div_four_b_ge {δ Cr : ℝ} (hδ : 0 < δ) (hCr : 1 + δ ≤ Cr)
    (hr : 1 + δ ≤ (d.b : ℝ) / d.a ∧ (d.b : ℝ) / d.a ≤ Cr) :
    δ / (16 * Cr * (1 + δ)) ≤ d.width / (4 * d.b) := by
  have ha : (0 : ℝ) < d.a := by exact_mod_cast NeZero.pos d.a
  have hb : (0 : ℝ) < d.b := by exact_mod_cast NeZero.pos d.b
  have hCrpos : 0 < Cr := by linarith
  have hab1 : (1 + δ) * (d.a : ℝ) ≤ d.b := by
    have h := (le_div_iff₀ ha).mp hr.1
    linarith
  have hab2 : (d.b : ℝ) ≤ Cr * d.a := by
    have h := (div_le_iff₀ ha).mp hr.2
    linarith
  have hu_le : (d.a : ℝ) / d.b ≤ 1 / (1 + δ) := by
    rw [div_le_div_iff₀ hb (by linarith)]
    nlinarith [hab1]
  have hu_ge : 1 / Cr ≤ (d.a : ℝ) / d.b := by
    rw [div_le_div_iff₀ hCrpos hb]
    nlinarith [hab2]
  have h1u : δ / (1 + δ) ≤ 1 - (d.a : ℝ) / d.b := by
    have he : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp; ring
    linarith [hu_le]
  have hprod : (1 / Cr) * (δ / (1 + δ)) ≤
      ((d.a : ℝ) / d.b) * (1 - (d.a : ℝ) / d.b) :=
    mul_le_mul hu_ge h1u (by positivity) (by
      have : (0 : ℝ) ≤ (d.a : ℝ) / d.b := by positivity
      linarith [hu_ge, hCrpos, this])
  have hwidth : d.width / (4 * d.b) =
      (((d.a : ℝ) / d.b) * (1 - (d.a : ℝ) / d.b)) / 16 := by
    rw [width, d.cast_shift]
    field_simp
    ring
  rw [hwidth]
  have hL : δ / (16 * Cr * (1 + δ)) = ((1 / Cr) * (δ / (1 + δ))) / 16 := by
    field_simp
  rw [hL]
  linarith [hprod]

/-- The coarse normalisation factor: `(4b) / √((4a)(4b)) = √(b / a) ≤ √Cr`.
`module: ratio-bank-decay.decay` -/
theorem four_b_div_sqrt_le {Cr : ℝ} (hr : (d.b : ℝ) / d.a ≤ Cr) :
    (4 * (d.b : ℝ)) / Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))) ≤ Real.sqrt Cr := by
  have ha : (0 : ℝ) < d.a := by exact_mod_cast NeZero.pos d.a
  have hb : (0 : ℝ) < d.b := by exact_mod_cast NeZero.pos d.b
  have hnn : 0 ≤ (4 * (d.b : ℝ)) / Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ))) := by
    positivity
  have hsq : ((4 * (d.b : ℝ)) / Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ)))) ^ 2 =
      (d.b : ℝ) / d.a := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  calc (4 * (d.b : ℝ)) / Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ)))
      = Real.sqrt (((4 * (d.b : ℝ)) /
          Real.sqrt ((4 * (d.a : ℝ)) * (4 * (d.b : ℝ)))) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ = Real.sqrt ((d.b : ℝ) / d.a) := by rw [hsq]
    _ ≤ Real.sqrt Cr := Real.sqrt_le_sqrt hr

/-- The detail normalisation factor: `(4b) / √((2D)(4b)) = √(2b / D) ≤ √(2B)`
when `b / D ≤ B`. `module: ratio-bank-decay.decay` -/
theorem four_b_div_sqrt_detail_le {B : ℝ} (hr : (d.b : ℝ) / d.shift ≤ B) :
    (4 * (d.b : ℝ)) / Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))) ≤
      Real.sqrt (2 * B) := by
  have hb : (0 : ℝ) < d.b := by exact_mod_cast NeZero.pos d.b
  have hD : (0 : ℝ) < d.shift := by exact_mod_cast NeZero.pos d.shift
  have hnn : 0 ≤ (4 * (d.b : ℝ)) / Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ))) := by
    positivity
  have hsq : ((4 * (d.b : ℝ)) / Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ)))) ^ 2 =
      2 * ((d.b : ℝ) / d.shift) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  calc (4 * (d.b : ℝ)) / Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ)))
      = Real.sqrt (((4 * (d.b : ℝ)) /
          Real.sqrt ((2 * (d.shift : ℝ)) * (4 * (d.b : ℝ)))) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ = Real.sqrt (2 * ((d.b : ℝ) / d.shift)) := by rw [hsq]
    _ ≤ Real.sqrt (2 * B) := Real.sqrt_le_sqrt (by linarith)

end CftAnyons.RatioBank
