/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PlaneWave
public import CftAnyons.Defs.SymmetricTransition

/-! # The one-particle bank of any ratio

Ratio bank data `d` fix integers `1 ≤ a < b` and a symmetric transition `G`. The bank maps a coarse
ring of `4 * d.a` sites and two detail rings of `2 * d.shift` sites to a fine ring of `4 * d.b`
sites.

`RatioBank.map` is a closed formula. The rules (B1), (B2) and (B3) that characterise it at every
twist are proved in `CftAnyons.Results.Modes.RatioBankRules`, because they need the orthonormality
of plane waves. Use those rules rather than the formula.
-/

@[expose] public section

open scoped InnerProductSpace Real

namespace CftAnyons

/-- Ratio bank data: integers `1 ≤ a < b` and a symmetric transition `G`. The coarse ring has
`4 * d.a` sites and the fine ring `4 * d.b` sites. `db: ratio-bank-data` -/
structure RatioBank where
  /-- A quarter of the number of coarse sites. -/
  a : ℕ
  /-- A quarter of the number of fine sites. -/
  b : ℕ
  /-- The transition function. -/
  G : ℝ → ℝ
  /-- The coarse ring is not empty. -/
  one_le_a : 1 ≤ a
  /-- The fine ring is strictly larger than the coarse ring. -/
  a_lt_b : a < b
  /-- The transition function is a symmetric transition. -/
  isSymmetricTransition : IsSymmetricTransition G

namespace RatioBank

variable (d : RatioBank)

instance : NeZero d.a := ⟨(Nat.zero_lt_of_lt d.one_le_a).ne'⟩

instance : NeZero d.b := ⟨(Nat.zero_lt_of_lt d.a_lt_b).ne'⟩

/-- The shift `D = b - a`. A detail ring has `2 * d.shift` sites. `db: ratio-bank-shift` -/
def shift : ℕ := d.b - d.a

/-- The shift is the real difference `b - a`, without truncation. `db: ratio-bank-shift` -/
theorem cast_shift : (d.shift : ℝ) = d.b - d.a := Nat.cast_sub d.a_lt_b.le

/-- The shift is at least one. `db: ratio-bank-shift` -/
theorem one_le_shift : 1 ≤ d.shift := Nat.sub_pos_of_lt d.a_lt_b

instance : NeZero d.shift := ⟨(Nat.zero_lt_of_lt d.one_le_shift).ne'⟩

/-- The mixing width `h = a D / (4 b)`. `db: ratio-bank-width` -/
noncomputable def width : ℝ := d.a * d.shift / (4 * d.b)

/-- The mixing width is positive. `db: ratio-bank-width` -/
theorem width_pos : 0 < d.width := by
  have ha := NeZero.pos d.a
  have hb := NeZero.pos d.b
  have hD := NeZero.pos d.shift
  unfold width
  positivity

/-- The mixing width is less than a quarter of `a`. `db: ratio-bank-width` -/
theorem width_lt_a : d.width < d.a / 4 := by
  have ha : (0 : ℝ) < d.a := mod_cast NeZero.pos d.a
  have hb : (0 : ℝ) < d.b := mod_cast NeZero.pos d.b
  rw [width, div_lt_div_iff₀ (by positivity) (by norm_num), cast_shift]
  nlinarith

/-- The mixing width is less than a quarter of the shift. `db: ratio-bank-width` -/
theorem width_lt_shift : d.width < d.shift / 4 := by
  have hD : (0 : ℝ) < d.shift := mod_cast NeZero.pos d.shift
  have hb : (0 : ℝ) < d.b := mod_cast NeZero.pos d.b
  have hab : (d.a : ℝ) < d.b := mod_cast d.a_lt_b
  rw [width, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The mixing angle `t(j) = (π / 2) G(j / h)`. `db: ratio-bank-angle` -/
noncomputable def angle (j : ℝ) : ℝ := π / 2 * d.G (j / d.width)

/-- The mixing angle vanishes at and below the lower end of the mixing window.
`db: ratio-bank-angle` -/
theorem angle_of_le {j : ℝ} (hj : j ≤ -d.width) : d.angle j = 0 := by
  rw [angle, d.isSymmetricTransition.eq_zero, mul_zero]
  rwa [div_le_iff₀ d.width_pos, neg_one_mul]

/-- The mixing angle is `π / 2` at and above the upper end of the mixing window.
`db: ratio-bank-angle` -/
theorem angle_of_ge {j : ℝ} (hj : d.width ≤ j) : d.angle j = π / 2 := by
  rw [angle, d.isSymmetricTransition.eq_one, mul_one]
  rwa [le_div_iff₀ d.width_pos, one_mul]

/-- The detail phase `φ(j) = π s G(j / h)` with the sign `s = (-1) ^ (D + 1)`.
`db: ratio-bank-detail-phase` -/
noncomputable def detailPhase (j : ℝ) : ℝ := π * (-1) ^ (d.shift + 1) * d.G (j / d.width)

/-- The detail phase vanishes at and below the lower end of the mixing window.
`db: ratio-bank-detail-phase` -/
theorem detailPhase_of_le {j : ℝ} (hj : j ≤ -d.width) : d.detailPhase j = 0 := by
  rw [detailPhase, d.isSymmetricTransition.eq_zero, mul_zero]
  rwa [div_le_iff₀ d.width_pos, neg_one_mul]

/-- The isometric inclusion of the coarse ring as the first summand of the input space. It extends a
vector by zero on both detail rings. `db: ratio-bank-coarse` -/
noncomputable def coarse : EuclideanSpace ℂ (Fin (4 * d.a)) →ₗᵢ[ℂ]
    EuclideanSpace ℂ (Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift)) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ .inl

/-- The isometric inclusion of a detail ring as the detail summand `δ` of the input space. Detail
ring `0` is the first detail summand and detail ring `1` the second. `db: ratio-bank-detail` -/
noncomputable def detail (δ : Fin 2) : EuclideanSpace ℂ (Fin (2 * d.shift)) →ₗᵢ[ℂ]
    EuclideanSpace ℂ (Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift)) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ
    (match δ with
      | 0 => Function.Embedding.inl.trans .inr
      | 1 => Function.Embedding.inr.trans .inr)

/-- The coordinates of a coarse vector in the input space. `db: ratio-bank-coarse` -/
theorem coarse_apply (v : EuclideanSpace ℂ (Fin (4 * d.a))) :
    ⇑(d.coarse v) = Sum.elim v fun _ ↦ 0 := by
  ext (x | x)
  · exact Sum.inl_injective.extend_apply _ _ x
  · exact Function.extend_apply' _ _ _ (by simp)

/-- The coordinates of a vector of detail ring `0` in the input space. `db: ratio-bank-detail` -/
theorem detail_zero_apply (v : EuclideanSpace ℂ (Fin (2 * d.shift))) :
    ⇑(d.detail 0 v) = Sum.elim (fun _ ↦ 0) (Sum.elim v fun _ ↦ 0) := by
  ext (x | x | x)
  · exact Function.extend_apply' _ _ _ (by simp)
  · exact (Sum.inr_injective.comp Sum.inl_injective).extend_apply _ _ x
  · exact Function.extend_apply' _ _ _ (by simp)

/-- The coordinates of a vector of detail ring `1` in the input space. `db: ratio-bank-detail` -/
theorem detail_one_apply (v : EuclideanSpace ℂ (Fin (2 * d.shift))) :
    ⇑(d.detail 1 v) = Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) v) := by
  ext (x | x | x)
  · exact Function.extend_apply' _ _ _ (by simp)
  · exact Function.extend_apply' _ _ _ (by simp)
  · exact (Sum.inr_injective.comp Sum.inr_injective).extend_apply _ _ x

/-- The coarse summand is orthogonal to both detail summands. `db: ratio-bank-detail` -/
theorem inner_coarse_detail (δ : Fin 2) (v : EuclideanSpace ℂ (Fin (4 * d.a)))
    (w : EuclideanSpace ℂ (Fin (2 * d.shift))) : ⟪d.coarse v, d.detail δ w⟫_ℂ = 0 := by
  fin_cases δ
  · simp [PiLp.inner_apply, coarse_apply, detail_zero_apply]
  · simp [PiLp.inner_apply, coarse_apply, detail_one_apply]

/-- The two detail summands are orthogonal. `db: ratio-bank-detail` -/
theorem inner_detail_detail {δ ε : Fin 2} (h : δ ≠ ε)
    (v w : EuclideanSpace ℂ (Fin (2 * d.shift))) : ⟪d.detail δ v, d.detail ε w⟫_ℂ = 0 := by
  fin_cases δ <;> fin_cases ε <;>
    simp [PiLp.inner_apply, detail_zero_apply, detail_one_apply] at h ⊢

/-- The ratio bank at twist `α`. The input is expanded in the plane waves of the labels
`j + 2 δ a` with `j ∈ (ℤ + α) ∩ (-a, a]` on the coarse ring, and of the labels
`q ∈ (ℤ + α) ∩ [-D + h, D + h)` on detail ring `δ`, and each of them is replaced by its image.

In the sums, `j` and `q` enumerate these two windows. The formula for the image of a detail wave is
that of (B3). For `q ≤ D - h` the angle and the phase at `q - D` vanish, and it is that of (B2).
The formula makes sense for every real `α`. The rules are `RatioBank.map_coarse_planeWave`,
`RatioBank.map_detail_planeWave` and `RatioBank.map_detail_planeWave_of_mixing`.
`db: ratio-bank` -/
noncomputable def map (α : ℝ) :
    EuclideanSpace ℂ (Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift)) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (4 * d.b)) :=
  ∑ δ : Fin 2,
    ((∑ i : Fin (2 * d.a),
      let j : ℝ := (⌊-d.a - α⌋ + 1 + (i : ℕ) : ℤ) + α
      (innerₛₗ ℂ (d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a)))).smulRight
        ((Real.cos (d.angle j) : ℂ) •
            planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) +
          (Real.sin (d.angle j) : ℂ) •
            planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b))) +
    ∑ i : Fin (2 * d.shift),
      let q : ℝ := (⌈-d.shift + d.width - α⌉ + (i : ℕ) : ℤ) + α
      (innerₛₗ ℂ (d.detail δ (planeWaveVec (2 * d.shift) q))).smulRight
        (Complex.exp (d.detailPhase (q - d.shift) * Complex.I) •
          (-(Real.sin (d.angle (q - d.shift)) : ℂ) •
              planeWaveVec (4 * d.b) (q - 2 * d.shift + 2 * (δ : ℕ) * d.b) +
            (Real.cos (d.angle (q - d.shift)) : ℂ) •
              planeWaveVec (4 * d.b) (q + 2 * (δ : ℕ) * d.b))))

end RatioBank

end CftAnyons
