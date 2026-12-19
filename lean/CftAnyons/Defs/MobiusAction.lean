/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ProperArc
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The real Möbius group acting on points and arcs -/

@[expose] public section

open scoped ComplexConjugate LinearAlgebra.Projectivization Matrix
open Matrix OnePoint Topology

namespace CftAnyons

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ
local notation "RP" => ℙ ℝ (Fin 2 → ℝ)

private theorem center_fixes_projective {g : SL} (hg : g ∈ Subgroup.center SL) (x : RP) :
    g • x = x := by
  obtain ⟨r, hr, hg⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  rw [← Projectivization.mk_rep x, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨r, ?_⟩
  rw [Matrix.SpecialLinearGroup.smul_def, ← hg, Matrix.smul_eq_mulVec, Matrix.scalar_apply]
  ext i
  exact (Matrix.mulVec_diagonal (fun _ : Fin 2 ↦ r) x.rep i).symm

private noncomputable def projectivePerm : PSL →* Equiv.Perm RP :=
  QuotientGroup.lift _ (MulAction.toPermHom SL RP) fun _ hg ↦
    MonoidHom.mem_ker.mpr (Equiv.ext (center_fixes_projective hg))

/-- The projective matrix action in compactified real-line coordinates. `db: net-mobius-action` -/
@[no_expose] noncomputable instance instMobiusMulAction : MulAction PSL (OnePoint ℝ) :=
  letI : MulAction PSL RP := MulAction.compHom RP projectivePerm
  (OnePoint.equivProjectivization ℝ).mulAction PSL

/-- A projective group element acts by the projectivization of its matrix representative.
`db: net-mobius-action` -/
theorem mobius_mk_smul (g : SL) (p : OnePoint ℝ) :
    (g : PSL) • p =
      (OnePoint.equivProjectivization ℝ).symm (g • OnePoint.equivProjectivization ℝ p) := by
  change (OnePoint.equivProjectivization ℝ).symm
    (projectivePerm (g : PSL) (OnePoint.equivProjectivization ℝ p)) = _
  rw [projectivePerm, QuotientGroup.lift_mk]
  rfl

/-- The projective matrix action in the finite real chart, including its pole.
`db: net-mobius-action` -/
theorem mobius_mk_smul_coe (g : SL) (x : ℝ) :
    (g : PSL) • (x : OnePoint ℝ) =
      if g 1 0 * x + g 1 1 = 0 then ∞ else
        ↑((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)) := by
  simp [mobius_mk_smul, Matrix.SpecialLinearGroup.smul_def, div_eq_inv_mul]

/-- The projective matrix action at infinity. `db: net-mobius-action` -/
theorem mobius_mk_smul_infty (g : SL) :
    (g : PSL) • (∞ : OnePoint ℝ) =
      if g 1 0 = 0 then ∞ else ↑(g 0 0 / g 1 0) := by
  simp [mobius_mk_smul, Matrix.SpecialLinearGroup.smul_def, div_eq_inv_mul]

private theorem continuous_projective_smul (g : SL) : Continuous ((g • ·) : RP → RP) := by
  rw [Projectivization.continuous_iff]
  exact Projectivization.continuous_mk
    (f := fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ g • v.val)
    (g.toLin'_equiv.val.toContinuousLinearEquiv.continuous.comp continuous_subtype_val)
    (fun v ↦ (smul_ne_zero_iff_ne g).mpr v.property)

/-- Each Möbius transformation is continuous on the compactified line. `db: net-mobius-action` -/
theorem continuous_mobius_smul (g : PSL) : Continuous ((g • ·) : OnePoint ℝ → OnePoint ℝ) := by
  induction g using QuotientGroup.induction_on with
  | _ g =>
    simpa only [mobius_mk_smul, Function.comp_def] using continuous_projectiveCoordinates_symm.comp
      ((continuous_projective_smul g).comp continuous_projectiveCoordinates)

private noncomputable def pointHomeomorph (g : PSL) : OnePoint ℝ ≃ₜ OnePoint ℝ where
  toEquiv := MulAction.toPerm g
  continuous_toFun := continuous_mobius_smul g
  continuous_invFun := continuous_mobius_smul g⁻¹

/-- The Möbius action on regions takes direct images. `db: net-mobius-arc-action` -/
@[no_expose] noncomputable instance instMobiusArcMulAction : MulAction PSL ProperArc where
  smul g I := I.map (pointHomeomorph g)
  one_smul I := by
    apply ProperArc.ext
    change ((1 : PSL) • ·) '' (I : Set (OnePoint ℝ)) = _
    simp
  mul_smul g h I := by
    apply ProperArc.ext
    change ((g * h) • ·) '' (I : Set (OnePoint ℝ)) = (g • ·) '' ((h • ·) '' _)
    simp [Set.image_image, mul_smul]

/-- On underlying sets the action is a direct image. `db: net-mobius-arc-action` -/
@[simp] theorem coe_mobius_smul_arc (g : PSL) (I : ProperArc) :
    (↑(g • I) : Set (OnePoint ℝ)) = (g • ·) '' (I : Set (OnePoint ℝ)) :=
  ProperArc.coe_map (pointHomeomorph g) I

/-- Möbius transformations preserve inclusion of arcs. `db: net-mobius-arc-action` -/
theorem mobius_smul_mono (g : PSL) : Monotone ((g • ·) : ProperArc → ProperArc) := by
  intro I J h
  exact Set.image_mono h

/-- Möbius transformations preserve disjointness of arcs. `db: net-mobius-arc-action` -/
theorem mobius_smul_disjoint (g : PSL) (I J : ProperArc) :
    Disjoint (↑(g • I) : Set (OnePoint ℝ)) (↑(g • J) : Set (OnePoint ℝ)) ↔
      Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) := by
  rw [coe_mobius_smul_arc, coe_mobius_smul_arc]
  exact Set.disjoint_image_iff (MulAction.toPerm g).injective

/-- Möbius transformations commute with taking complementary arcs. `db: net-mobius-arc-action` -/
theorem mobius_smul_compl (g : PSL) (I : ProperArc) : g • I.compl = (g • I).compl := by
  apply ProperArc.ext
  rw [coe_mobius_smul_arc, ProperArc.coe_compl, ProperArc.coe_compl, coe_mobius_smul_arc]
  change (pointHomeomorph g) '' interior ((I : Set (OnePoint ℝ))ᶜ) =
    interior (((pointHomeomorph g) '' (I : Set (OnePoint ℝ)))ᶜ)
  rw [Homeomorph.image_interior, Homeomorph.image_compl]

private noncomputable def rotationMatrix (θ : ℝ) : SL :=
  ⟨!![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)], by
    simp only [Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Matrix.cons_val_fin_one]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]⟩

/-- Counterclockwise rotation through `θ` radians in the Cayley coordinate.
`db: net-mobius-rotation` -/
@[no_expose] noncomputable def mobiusRot (θ : ℝ) : PSL := rotationMatrix θ

/-- The rotation subgroup is continuous in the quotient of the matrix subspace topology.
`db: net-mobius-rotation` -/
theorem continuous_mobiusRot : Continuous mobiusRot := by
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  change Continuous fun θ : ℝ ↦
    (!![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)] :
      Matrix (Fin 2) (Fin 2) ℝ)
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> fun_prop

/-- Adding angles composes rotations. `db: net-mobius-rotation` -/
theorem mobiusRot_add (θ φ : ℝ) : mobiusRot (θ + φ) = mobiusRot θ * mobiusRot φ := by
  change ((rotationMatrix (θ + φ)) : PSL) = ↑(rotationMatrix θ * rotationMatrix φ)
  congr 1
  apply Subtype.ext
  change (rotationMatrix (θ + φ) : Matrix (Fin 2) (Fin 2) ℝ) =
    ((rotationMatrix θ * rotationMatrix φ : SL) : Matrix (Fin 2) (Fin 2) ℝ)
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      add_div, Real.cos_add, Real.sin_add] <;> ring

/-- A full turn is the identity in the projective group. `db: net-mobius-rotation` -/
theorem mobiusRot_two_pi : mobiusRot (2 * Real.pi) = 1 := by
  change (rotationMatrix (2 * Real.pi) : PSL) = ↑(1 : SL)
  rw [QuotientGroup.eq_iff_div_mem, div_one, Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨-1, by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.scalar_apply, mul_div_cancel_left₀]

/-- The rotation parameter has period `2π`. `db: net-mobius-rotation` -/
theorem mobiusRot_periodic : Function.Periodic mobiusRot (2 * Real.pi) :=
  fun θ ↦ by rw [mobiusRot_add, mobiusRot_two_pi, mul_one]

/-- An angle of `θ` acts on the unit circle by multiplication by `exp (i * θ)`.
`db: net-mobius-rotation` -/
theorem netCayley_rot_smul (θ : ℝ) (p : OnePoint ℝ) :
    netCayley (mobiusRot θ • p) = Circle.exp θ * netCayley p := by
  let q := OnePoint.equivProjectivization ℝ p
  let v := q.rep
  have hv : v ≠ 0 := q.rep_ne_zero
  have he : Projectivization.mk ℝ v hv = OnePoint.equivProjectivization ℝ p := q.mk_rep
  have hp : (OnePoint.equivProjectivization ℝ).symm (Projectivization.mk ℝ v hv) = p := by
    rw [he, Equiv.symm_apply_apply]
  have hmul :
      Complex.mk ((rotationMatrix θ • v) 1) ((rotationMatrix θ • v) 0) =
        (Circle.exp (θ / 2) : ℂ) * Complex.mk (v 1) (v 0) := by
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_fin_two]
    apply Complex.ext <;>
      simp only [rotationMatrix, Subtype.coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im]; ring
  apply Circle.ext
  rw [mobiusRot, mobius_mk_smul, ← he, Projectivization.smul_mk, Circle.coe_mul, ← hp,
    netCayley_projective_mk, netCayley_projective_mk]
  change Complex.mk ((rotationMatrix θ • v) 1) ((rotationMatrix θ • v) 0) /
    conj (Complex.mk ((rotationMatrix θ • v) 1) ((rotationMatrix θ • v) 0)) =
    (Circle.exp θ : ℂ) * (Complex.mk (v 1) (v 0) / conj (Complex.mk (v 1) (v 0)))
  rw [hmul, map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_div_mul_comm, div_inv_eq_mul,
    ← Circle.coe_mul, ← Circle.exp_add, add_halves]

/-- Translation through `t` in the real Cayley coordinate. `db: net-mobius-translation` -/
noncomputable def mobiusTranslate (t : ℝ) : PSL :=
  (Matrix.SpecialLinearGroup.mk !![(1 : ℝ), t; 0, 1] (by simp [Matrix.det_fin_two]) : SL)

/-- Translations add their parameter to finite real coordinates. `db: net-mobius-translation` -/
@[simp] theorem mobiusTranslate_smul_coe (t x : ℝ) :
    mobiusTranslate t • (x : OnePoint ℝ) = ↑(x + t) := by
  simp [mobiusTranslate, mobius_mk_smul_coe]

/-- Translations fix infinity. `db: net-mobius-translation` -/
@[simp] theorem mobiusTranslate_smul_infty (t : ℝ) :
    mobiusTranslate t • (∞ : OnePoint ℝ) = ∞ := by
  simp [mobiusTranslate, mobius_mk_smul_infty]

/-- Dilation by `exp s` in the real Cayley coordinate. `db: net-mobius-dilation` -/
noncomputable def mobiusDilate (s : ℝ) : PSL :=
  (Matrix.SpecialLinearGroup.mk !![Real.exp (s / 2), 0; 0, Real.exp (-(s / 2))] (by
    simp [Matrix.det_fin_two, Real.exp_neg]) : SL)

/-- Dilations multiply finite real coordinates by `exp s`. `db: net-mobius-dilation` -/
@[simp] theorem mobiusDilate_smul_coe (s x : ℝ) :
    mobiusDilate s • (x : OnePoint ℝ) = ↑(Real.exp s * x) := by
  have h : Real.exp (s / 2) * x / Real.exp (-(s / 2)) = Real.exp s * x := by
    rw [Real.exp_neg, div_inv_eq_mul, mul_right_comm, ← Real.exp_add, add_halves]
  simpa [mobiusDilate, mobius_mk_smul_coe] using h

/-- Dilations fix infinity. `db: net-mobius-dilation` -/
@[simp] theorem mobiusDilate_smul_infty (s : ℝ) :
    mobiusDilate s • (∞ : OnePoint ℝ) = ∞ := by
  simp [mobiusDilate, mobius_mk_smul_infty]

end CftAnyons
