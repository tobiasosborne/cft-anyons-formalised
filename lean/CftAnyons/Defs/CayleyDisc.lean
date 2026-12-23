/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UltralocalNet

/-!
# Real matrices of determinant one in the coordinate of the unit disc

A real matrix `g` of determinant one acts on the vectors `v` of the plane. In the complex coordinate
`w = v 1 + i v 0` this is `w ↦ α w + β conj w` with two complex numbers `α`, `β` and
`|α|² - |β|² = 1`. The circle of the net has the coordinate `z = w / conj w`, on which `g` acts by
`z ↦ (α z + β) / (conj β z + conj α)`. The same formula is the action on the closed unit disc.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate

namespace CftAnyons

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

/-! ### The coefficients -/

/-- The coefficient of `w` in the action of `g` in the complex coordinate `w = v 1 + i v 0`.
`db: cayley-coefficients` -/
noncomputable def cayleyA (g : SL) : ℂ := ⟨(g 0 0 + g 1 1) / 2, (g 0 1 - g 1 0) / 2⟩

/-- The coefficient of `conj w` in the action of `g` in the complex coordinate `w = v 1 + i v 0`.
`db: cayley-coefficients` -/
noncomputable def cayleyB (g : SL) : ℂ := ⟨(g 1 1 - g 0 0) / 2, (g 0 1 + g 1 0) / 2⟩

/-- The determinant in the complex coordinate. `db: cayley-coefficients` -/
theorem norm_sq_cayleyA_sub (g : SL) : ‖cayleyA g‖ ^ 2 - ‖cayleyB g‖ ^ 2 = 1 := by
  have h := g.det_coe
  rw [det_fin_two] at h
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [cayleyA, cayleyB]
  linarith

/-- The second coefficient is smaller than the first. `db: cayley-coefficients` -/
theorem norm_cayleyB_lt (g : SL) : ‖cayleyB g‖ < ‖cayleyA g‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  linarith [norm_sq_cayleyA_sub g]

/-- The first coefficient of a product. `db: cayley-coefficients` -/
theorem cayleyA_mul (g h : SL) :
    cayleyA (g * h) = cayleyA g * cayleyA h + cayleyB g * conj (cayleyB h) := by
  apply Complex.ext <;>
    simp [cayleyA, cayleyB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The second coefficient of a product. `db: cayley-coefficients` -/
theorem cayleyB_mul (g h : SL) :
    cayleyB (g * h) = cayleyA g * cayleyB h + cayleyB g * conj (cayleyA h) := by
  apply Complex.ext <;>
    simp [cayleyA, cayleyB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem continuous_entry (i j : Fin 2) : Continuous fun g : SL ↦ g i j :=
  (continuous_apply j).comp (SpecialLinearGroup.continuous_apply _ continuous_id i)

/-- The first coefficient is continuous. `db: cayley-coefficients` -/
theorem continuous_cayleyA : Continuous cayleyA :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((((continuous_entry 0 0).add (continuous_entry 1 1)).div_const 2).prodMk
      (((continuous_entry 0 1).sub (continuous_entry 1 0)).div_const 2))

/-- The second coefficient is continuous. `db: cayley-coefficients` -/
theorem continuous_cayleyB : Continuous cayleyB :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((((continuous_entry 1 1).sub (continuous_entry 0 0)).div_const 2).prodMk
      (((continuous_entry 0 1).add (continuous_entry 1 0)).div_const 2))

/-- The Möbius action in the Cayley coordinate. `db: cayley-coefficients` -/
theorem netCayley_smul_mul (g : SL) (p : OnePoint ℝ) :
    (netCayley ((g : PSL) • p) : ℂ) * (conj (cayleyA g) + conj (cayleyB g) * netCayley p) =
      cayleyA g * netCayley p + cayleyB g := by
  obtain ⟨v, hv, rfl⟩ : ∃ (v : Fin 2 → ℝ) (hv : v ≠ 0),
      (OnePoint.equivProjectivization ℝ).symm (Projectivization.mk ℝ v hv) = p :=
    ⟨_, (OnePoint.equivProjectivization ℝ p).rep_ne_zero, by
      rw [Projectivization.mk_rep, Equiv.symm_apply_apply]⟩
  have hgv : g • v ≠ 0 := (smul_ne_zero_iff_ne g).mpr hv
  have hne {u : Fin 2 → ℝ} (hu : u ≠ 0) : Complex.mk (u 1) (-u 0) ≠ 0 := by
    refine fun h ↦ hu (funext fun i ↦ ?_)
    fin_cases i
    · simpa using congrArg Complex.im h
    · simpa using congrArg Complex.re h
  have h₁ : Complex.mk ((g • v) 1) ((g • v) 0) =
      cayleyA g * Complex.mk (v 1) (v 0) + cayleyB g * Complex.mk (v 1) (-v 0) := by
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_fin_two]
    apply Complex.ext <;> simp [cayleyA, cayleyB] <;> ring
  have h₂ : Complex.mk ((g • v) 1) (-(g • v) 0) =
      conj (cayleyA g) * Complex.mk (v 1) (-v 0) + conj (cayleyB g) * Complex.mk (v 1) (v 0) := by
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_fin_two]
    apply Complex.ext <;> simp [cayleyA, cayleyB] <;> ring
  have h₃ := hne hgv
  have h₄ := hne hv
  rw [mobius_mk_smul, Equiv.apply_symm_apply, Projectivization.smul_mk, netCayley_projective_mk,
    netCayley_projective_mk, h₁]
  rw [h₂] at h₃ ⊢
  generalize Complex.mk (v 1) (v 0) = w, Complex.mk (v 1) (-v 0) = w' at h₃ h₄ ⊢
  have h₅ : conj (cayleyA g) + conj (cayleyB g) * (w / w') =
      (conj (cayleyA g) * w' + conj (cayleyB g) * w) / w' := by field_simp
  rw [h₅, div_mul_div_cancel₀ h₃, add_div, mul_div_assoc, mul_div_cancel_right₀ _ h₄]

/-! ### The action on the disc -/

/-- The action of a real matrix of determinant one on the closed unit disc, in the coordinate in
which the points of the circle are the images of the Cayley map. `db: disc-action` -/
noncomputable def discAct (g : SL) (w : ℂ) : ℂ :=
  (cayleyA g * w + cayleyB g) / (conj (cayleyB g) * w + conj (cayleyA g))

/-- The denominator does not vanish on the closed disc. `db: disc-action` -/
theorem discAct_denom_ne_zero (g : SL) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    conj (cayleyB g) * w + conj (cayleyA g) ≠ 0 := by
  intro h
  have h₁ : ‖cayleyA g‖ = ‖cayleyB g‖ * ‖w‖ := by
    rw [← RCLike.norm_conj (cayleyA g), ← RCLike.norm_conj (cayleyB g), ← norm_mul,
      eq_neg_of_add_eq_zero_right h, norm_neg]
  exact (norm_cayleyB_lt g).not_ge
    (h₁.trans_le (mul_le_of_le_one_right (norm_nonneg _) hw))

/-- The defect from the circle: `|conj β w + conj α|² - |α w + β|² = 1 - |w|²`.
`db: disc-action` -/
theorem norm_sq_denom_sub (g : SL) (w : ℂ) :
    ‖conj (cayleyB g) * w + conj (cayleyA g)‖ ^ 2 - ‖cayleyA g * w + cayleyB g‖ ^ 2 =
      1 - ‖w‖ ^ 2 := by
  have h := norm_sq_cayleyA_sub g
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
  linear_combination (1 - w.re * w.re - w.im * w.im) * h

/-- The action keeps the open unit disc. `db: disc-action` -/
theorem norm_discAct_lt_one (g : SL) {w : ℂ} (hw : ‖w‖ < 1) : ‖discAct g w‖ < 1 := by
  rw [discAct, norm_div, div_lt_one (norm_pos_iff.mpr (discAct_denom_ne_zero g hw.le))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have := norm_sq_denom_sub g w
  nlinarith [norm_nonneg w]

/-- The unit matrix acts trivially. `db: disc-action` -/
theorem discAct_one (w : ℂ) : discAct 1 w = w := by
  have h₁ : cayleyA 1 = 1 := by apply Complex.ext <;> simp [cayleyA]
  have h₂ : cayleyB 1 = 0 := by apply Complex.ext <;> simp [cayleyB]
  simp [discAct, h₁, h₂]

/-- The denominators multiply like a cocycle. `db: disc-action` -/
theorem discAct_denom_mul (g h : SL) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    conj (cayleyB (g * h)) * w + conj (cayleyA (g * h)) =
      (conj (cayleyB g) * discAct h w + conj (cayleyA g)) *
        (conj (cayleyB h) * w + conj (cayleyA h)) := by
  have hd := discAct_denom_ne_zero h hw
  rw [discAct, cayleyA_mul, cayleyB_mul]
  simp only [map_add, map_mul, Complex.conj_conj]
  field_simp
  ring

/-- The matrices act as a group on the open unit disc. `db: disc-action` -/
theorem discAct_mul (g h : SL) {w : ℂ} (hw : ‖w‖ < 1) :
    discAct (g * h) w = discAct g (discAct h w) := by
  have hd := discAct_denom_ne_zero h hw.le
  have hd' := discAct_denom_ne_zero (g * h) hw.le
  rw [discAct_denom_mul g h hw.le] at hd'
  have hn : cayleyA (g * h) * w + cayleyB (g * h) =
      (cayleyA g * discAct h w + cayleyB g) * (conj (cayleyB h) * w + conj (cayleyA h)) := by
    rw [discAct, cayleyA_mul, cayleyB_mul]
    field_simp
    ring
  rw [discAct, discAct_denom_mul g h hw.le, hn, mul_div_mul_right _ _ hd, ← discAct]

/-- On the circle the action is that of the net. `db: disc-action` -/
theorem netCayley_smul (g : SL) (p : OnePoint ℝ) :
    (netCayley ((g : PSL) • p) : ℂ) = discAct g (netCayley p) := by
  rw [discAct, eq_div_iff (discAct_denom_ne_zero g (Circle.norm_coe _).le), ← netCayley_smul_mul,
    add_comm]

end CftAnyons
