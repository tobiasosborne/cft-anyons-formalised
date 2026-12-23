/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The universal covering group of the Möbius group

The group is realised by pairs of a real matrix of determinant one and a lift of its action on the
rays of the plane, in turns of the circle. The file defines it with its topology, the projection to
the Möbius group, the rotations and the lifted dilations, and shows that it is a topological group,
that the projection and the rotations are continuous homomorphisms, and that the lift describes the
action on the points of the circle.
-/

@[expose] public section

open Filter OnePoint Set Topology

namespace CftAnyons

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

/-- The universal covering group of the Möbius group: the pairs of a real matrix `g` of determinant
one and a map `f` of the line, increasing and bijective with `f (t + 1) = f t + 1`, which lifts the
action of `g` on the rays of the plane, in turns of the circle: `g` maps the vector
`(sin πt, cos πt)` to a positive multiple of the one for `f t`. It has the topology induced by
`(g, f) ↦ (g, f 0)`. That it is simply connected is not proved here.
`db: mobius-cover` -/
def mobiusCover : Subgroup (SL × CircleDeg1Liftˣ) where
  carrier := {p | ∀ t : ℝ, ∃ r : ℝ, 0 < r ∧
    (p.1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![Real.sin (Real.pi * t), Real.cos (Real.pi * t)] =
      r • ![Real.sin (Real.pi * p.2 t), Real.cos (Real.pi * p.2 t)]}
  mul_mem' {p q} hp hq t := by
    obtain ⟨r, hr, h⟩ := hq t
    obtain ⟨s, hs, h'⟩ := hp (q.2 t)
    refine ⟨r * s, mul_pos hr hs, ?_⟩
    rw [Prod.fst_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_smul, h', smul_smul]
    rfl
  one_mem' t := ⟨1, one_pos, by simp⟩
  inv_mem' {p} hp t := by
    obtain ⟨r, hr, h⟩ := hp ((p.2⁻¹ : CircleDeg1Liftˣ) t)
    rw [CircleDeg1Lift.units_apply_inv_apply] at h
    refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
    have h2 : ((p.1⁻¹ : SL) : Matrix (Fin 2) (Fin 2) ℝ).mulVec
        ((p.1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec
          ![Real.sin (Real.pi * (p.2⁻¹ : CircleDeg1Liftˣ) t),
            Real.cos (Real.pi * (p.2⁻¹ : CircleDeg1Liftˣ) t)]) =
        ![Real.sin (Real.pi * (p.2⁻¹ : CircleDeg1Liftˣ) t),
          Real.cos (Real.pi * (p.2⁻¹ : CircleDeg1Liftˣ) t)] := by
      rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    rw [h, Matrix.mulVec_smul] at h2
    rw [Prod.fst_inv, Prod.snd_inv, ← h2, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

namespace mobiusCover

/-- A pair is close to another if the matrices are close and the lifts are close at `0`.
`db: mobius-cover` -/
instance : TopologicalSpace mobiusCover :=
  TopologicalSpace.induced (fun g ↦ ((g : SL × CircleDeg1Liftˣ).1, (g : SL × CircleDeg1Liftˣ).2 0))
    inferInstance

/-- The projection to the Möbius group: it forgets the lift. `db: mobius-cover-projection` -/
def toMobius : mobiusCover →* PSL :=
  (QuotientGroup.mk' _).comp ((MonoidHom.fst SL CircleDeg1Liftˣ).comp mobiusCover.subtype)

/-- The rotation by `x` turns: `x = 1` is the full turn, which is not the identity.
`db: mobius-cover-rotation` -/
noncomputable def rot (x : ℝ) : mobiusCover :=
  ⟨(⟨!![Real.cos (Real.pi * x), Real.sin (Real.pi * x);
      -Real.sin (Real.pi * x), Real.cos (Real.pi * x)], by
        rw [Matrix.det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]⟩,
    CircleDeg1Lift.translate (Multiplicative.ofAdd x)), fun t ↦ ⟨1, one_pos, by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_add,
        Real.sin_add, Real.cos_add] <;> ring⟩⟩

end mobiusCover

open mobiusCover

/-- The dilation by `exp s` of the real chart, lifted with the fixed point `0`: the lift of the
matrix `diag (exp (s/2), exp (-s/2))` that fixes `0`.
`db: mobius-cover-dilation` -/
def IsLiftedDilation (g : mobiusCover) : Prop :=
  ∃ s : ℝ, ((g : SL × CircleDeg1Liftˣ).1 : Matrix (Fin 2) (Fin 2) ℝ) =
    !![Real.exp (s / 2), 0; 0, Real.exp (-(s / 2))] ∧ (g : SL × CircleDeg1Liftˣ).2 0 = 0

namespace mobiusCover

/-- The rotation by `x` turns projects to the rotation through `2πx`.
`db: mobius-cover-rotation` -/
theorem toMobius_rot (x : ℝ) : toMobius (rot x) = mobiusRot (2 * Real.pi * x) := by
  obtain ⟨g, hg, hm⟩ := mobiusRot_matrix (2 * Real.pi * x)
  rw [← hg]
  change (((rot x : SL × CircleDeg1Liftˣ).1 : SL) : PSL) = _
  congr 1
  apply Subtype.ext
  rw [hm, show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  rfl

/-- The rotations depend continuously on the number of turns. `db: mobius-cover-rotation` -/
theorem continuous_rot : Continuous rot := by
  refine continuous_induced_rng.2 (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_)
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> fun_prop
  · change Continuous fun x : ℝ ↦ x + 0
    fun_prop

/-- The rotations are a one-parameter group. `db: mobius-cover-rotation` -/
theorem rot_add (x y : ℝ) : rot (x + y) = rot x * rot y := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) (Units.ext (CircleDeg1Lift.ext fun t ↦ ?_))
  · change _ = ((rot x : SL × CircleDeg1Liftˣ).1 * (rot y : SL × CircleDeg1Liftˣ).1 : SL).1
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_two, mul_add, Real.cos_add, Real.sin_add] <;> ring
  · change x + y + t = x + (y + t)
    ring

private theorem circleTurnPoint_eq_ite (t : ℝ) : circleTurnPoint t =
    if Real.cos (Real.pi * t) = 0 then ∞ else
      ((Real.sin (Real.pi * t) / Real.cos (Real.pi * t) : ℝ) : OnePoint ℝ) := by
  split_ifs with h
  · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
    rw [← circleTurnPoint_half k]
    congr 1
    refine mul_left_cancel₀ Real.pi_ne_zero (hk.trans ?_)
    ring
  · have h₁ := Int.floor_le (t + 1 / 2)
    have h₂ := Int.lt_floor_add_one (t + 1 / 2)
    set k := ⌊t + 1 / 2⌋
    rw [circleTurnPoint_eq_tan (k := k) (lt_of_le_of_ne (by linarith) fun he ↦ h ?_)
      (by linarith), mul_sub, mul_comm Real.pi (k : ℝ), Real.tan_sub_int_mul_pi,
      Real.tan_eq_sin_div_cos]
    refine Real.cos_eq_zero_iff.2 ⟨k - 1, ?_⟩
    rw [← he]
    push_cast
    ring

/-- The lift describes the action of the Möbius group on the points of the circle.
`db: mobius-cover-projection` -/
theorem toMobius_smul_circleTurnPoint (g : mobiusCover) (t : ℝ) :
    toMobius g • circleTurnPoint t = circleTurnPoint ((g : SL × CircleDeg1Liftˣ).2 t) := by
  obtain ⟨r, hr, h⟩ := g.2 t
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_fin_one] at h0 h1
  change (((g : SL × CircleDeg1Liftˣ).1 : SL) : PSL) • _ = _
  rw [circleTurnPoint_eq_ite t, circleTurnPoint_eq_ite ((g : SL × CircleDeg1Liftˣ).2 t)]
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * t)
  generalize Real.sin (Real.pi * t) = s at *
  generalize Real.cos (Real.pi * t) = c at *
  generalize Real.sin (Real.pi * (g : SL × CircleDeg1Liftˣ).2 t) = s' at *
  generalize Real.cos (Real.pi * (g : SL × CircleDeg1Liftˣ).2 t) = c' at *
  by_cases hc : c = 0
  · have hs : s ≠ 0 := by rintro rfl; simp [hc] at hsq
    subst hc
    simp only [mul_zero, add_zero] at h0 h1
    rw [ite_eq_left rfl, mobius_mk_smul_infty]
    by_cases hc' : c' = 0
    · rw [ite_eq_left hc', ite_eq_left]
      simpa [hc', hs] using h1
    · have : (g : SL × CircleDeg1Liftˣ).1 1 0 ≠ 0 := fun h' ↦ by
        rw [h', zero_mul] at h1
        exact mul_ne_zero hr.ne' hc' h1.symm
      rw [ite_eq_right hc', ite_eq_right this]
      congr 1
      rw [div_eq_div_iff this hc']
      refine mul_left_cancel₀ (mul_ne_zero hs hr.ne') ?_
      linear_combination (r * c') * h0 - (r * s') * h1
  · rw [ite_eq_right hc, mobius_mk_smul_coe]
    have e1 : (g : SL × CircleDeg1Liftˣ).1 1 0 * (s / c) + (g : SL × CircleDeg1Liftˣ).1 1 1 =
        r * c' / c := by rw [← h1]; field_simp
    have e0 : (g : SL × CircleDeg1Liftˣ).1 0 0 * (s / c) + (g : SL × CircleDeg1Liftˣ).1 0 1 =
        r * s' / c := by rw [← h0]; field_simp
    rw [e1, e0]
    by_cases hc' : c' = 0
    · simp [hc']
    · rw [ite_eq_right hc', ite_eq_right (div_ne_zero (mul_ne_zero hr.ne' hc') hc)]
      congr 1
      field_simp

private theorem continuous_coords : Continuous fun g : mobiusCover ↦
    ((g : SL × CircleDeg1Liftˣ).1, (g : SL × CircleDeg1Liftˣ).2 0) :=
  continuous_induced_dom

private theorem continuous_matrix_fst :
    Continuous fun g : mobiusCover ↦ (g : SL × CircleDeg1Liftˣ).1 :=
  (continuous_fst (X := SL) (Y := ℝ)).comp continuous_coords

private theorem continuous_lift_zero :
    Continuous fun g : mobiusCover ↦ (g : SL × CircleDeg1Liftˣ).2 0 :=
  (continuous_snd (X := SL) (Y := ℝ)).comp continuous_coords

/-- The projection to the Möbius group is continuous. `db: mobius-cover-projection` -/
theorem continuous_toMobius : Continuous toMobius :=
  continuous_quotient_mk'.comp continuous_matrix_fst

/-! ### The covering group is a topological group -/

private theorem strictMono_lift (f : CircleDeg1Liftˣ) : StrictMono f := by
  simpa using (CircleDeg1Lift.toOrderIso f).strictMono

private theorem continuous_lift (f : CircleDeg1Liftˣ) : Continuous f := by
  simpa using (CircleDeg1Lift.toOrderIso f).continuous

/-- The image of the vector of the turn `t`. -/
private noncomputable def im (g : mobiusCover) (t : ℝ) : Fin 2 → ℝ :=
  ((g : SL × CircleDeg1Liftˣ).1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec
    ![Real.sin (Real.pi * t), Real.cos (Real.pi * t)]

private theorem continuous_im (t : ℝ) (i : Fin 2) : Continuous fun g ↦ im g t i := by
  have entry (i j : Fin 2) : Continuous fun g : mobiusCover ↦ (g : SL × CircleDeg1Liftˣ).1 i j :=
    (continuous_apply j).comp
      (Matrix.SpecialLinearGroup.continuous_apply _ continuous_matrix_fst i)
  simp only [im, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((entry i 0).mul continuous_const).add ((entry i 1).mul continuous_const)

/-- For `0 ≤ t < 1` the lift at `t` is an explicit function of the matrix and the lift at `0`. -/
private theorem lift_eq_arccos (g : mobiusCover) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    (g : SL × CircleDeg1Liftˣ).2 t = (g : SL × CircleDeg1Liftˣ).2 0 +
      Real.arccos ((im g t 0 * im g 0 0 + im g t 1 * im g 0 1) /
        (√(im g t 0 ^ 2 + im g t 1 ^ 2) * √(im g 0 0 ^ 2 + im g 0 1 ^ 2))) / Real.pi := by
  obtain ⟨r, hr, h⟩ := g.2 t
  obtain ⟨r', hr', h'⟩ := g.2 0
  change im g t = _ at h
  change im g 0 = _ at h'
  set f := (g : SL × CircleDeg1Liftˣ).2
  have hle : f 0 ≤ f t := (strictMono_lift f).monotone h0
  have hlt : f t < f 0 + 1 := by
    have := strictMono_lift f h1
    rwa [show (1 : ℝ) = 0 + 1 by ring, CircleDeg1Lift.map_add_one] at this
  have key : (im g t 0 * im g 0 0 + im g t 1 * im g 0 1) /
      (√(im g t 0 ^ 2 + im g t 1 ^ 2) * √(im g 0 0 ^ 2 + im g 0 1 ^ 2)) =
      Real.cos (Real.pi * (f t - f 0)) := by
    rw [h, h']
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one,
      Real.sqrt_sq hr.le, Real.sqrt_sq hr'.le]
    rw [mul_sub, Real.cos_sub]
    field_simp
    ring
  rw [key, Real.arccos_cos (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
  field_simp
  ring

private theorem im_sq_pos (g : mobiusCover) (t : ℝ) : 0 < im g t 0 ^ 2 + im g t 1 ^ 2 := by
  obtain ⟨r, hr, h⟩ := g.2 t
  change im g t = _ at h
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  positivity

private theorem continuous_lift_apply (t : ℝ) :
    Continuous fun g : mobiusCover ↦ (g : SL × CircleDeg1Liftˣ).2 t := by
  have hfr (g : mobiusCover) : (g : SL × CircleDeg1Liftˣ).2 t =
      (g : SL × CircleDeg1Liftˣ).2 (Int.fract t) + ⌊t⌋ := by
    rw [← CircleDeg1Lift.map_add_int, Int.fract_add_floor]
  simp only [hfr, lift_eq_arccos _ (Int.fract_nonneg t) (Int.fract_lt_one t)]
  refine (continuous_lift_zero.add (Continuous.div_const (Real.continuous_arccos.comp
    (Continuous.div ?_ ?_ fun g ↦ ?_)) _)).add continuous_const
  · exact ((continuous_im _ 0).mul (continuous_im _ 0)).add
      ((continuous_im _ 1).mul (continuous_im _ 1))
  · exact (((continuous_im _ 0).pow 2).add ((continuous_im _ 1).pow 2)).sqrt.mul
      (((continuous_im _ 0).pow 2).add ((continuous_im _ 1).pow 2)).sqrt
  · exact (mul_pos (Real.sqrt_pos.2 (im_sq_pos g _)) (Real.sqrt_pos.2 (im_sq_pos g _))).ne'

private theorem continuous_lift_uncurry :
    Continuous fun p : mobiusCover × ℝ ↦ (p.1 : SL × CircleDeg1Liftˣ).2 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g, t⟩ ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨s, hs, hst⟩ : ∃ s, a < (g : SL × CircleDeg1Liftˣ).2 s ∧ s < t :=
      (((continuous_lift _).continuousAt.eventually (lt_mem_nhds ha)).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ s in 𝓝[<] t, _).exists
    filter_upwards [prod_mem_nhds ((continuous_lift_apply s).continuousAt.eventually
      (lt_mem_nhds hs)) (lt_mem_nhds hst)] with p hp
    exact hp.1.trans (strictMono_lift _ hp.2)
  · obtain ⟨s, hs, hst⟩ : ∃ s, (g : SL × CircleDeg1Liftˣ).2 s < a ∧ t < s :=
      (((continuous_lift _).continuousAt.eventually (gt_mem_nhds ha)).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] t, _).exists
    filter_upwards [prod_mem_nhds ((continuous_lift_apply s).continuousAt.eventually
      (gt_mem_nhds hs)) (gt_mem_nhds hst)] with p hp
    exact (strictMono_lift _ hp.2).trans hp.1

/-- The covering group is a topological group. `db: mobius-cover` -/
instance isTopologicalGroup : IsTopologicalGroup mobiusCover where
  continuous_mul := continuous_induced_rng.2 <|
    ((continuous_matrix_fst.comp continuous_fst).mul
      (continuous_matrix_fst.comp continuous_snd)).prodMk
      (continuous_lift_uncurry.comp
        (continuous_fst.prodMk (continuous_lift_zero.comp continuous_snd)))
  continuous_inv := by
    refine continuous_induced_rng.2 (continuous_matrix_fst.inv.prodMk ?_)
    change Continuous fun g : mobiusCover ↦ ((g : SL × CircleDeg1Liftˣ).2⁻¹ : CircleDeg1Liftˣ) 0
    have hinv (f : CircleDeg1Liftˣ) : f ((f⁻¹ : CircleDeg1Liftˣ) 0) = 0 :=
      CircleDeg1Lift.units_apply_inv_apply f 0
    refine continuous_iff_continuousAt.2 fun g ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · filter_upwards [(continuous_lift_apply a).continuousAt.eventually (gt_mem_nhds
        ((strictMono_lift _ ha).trans_eq (hinv _)))] with p hp
      exact (strictMono_lift _).lt_iff_lt.1 (hp.trans_eq (hinv _).symm)
    · filter_upwards [(continuous_lift_apply a).continuousAt.eventually (lt_mem_nhds
        ((hinv _).symm.trans_lt (strictMono_lift _ ha)))] with p hp
      exact (strictMono_lift _).lt_iff_lt.1 ((hinv _).trans_lt hp)

end mobiusCover

end CftAnyons
