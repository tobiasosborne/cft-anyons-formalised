/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Topology.Algebra.Order.Field

/-! # The Cayley homeomorphism for the real projective line -/

@[expose] public section

open scoped ComplexConjugate LinearAlgebra.Projectivization
open Complex Filter Function OnePoint Topology

namespace CftAnyons

private abbrev RP := ℙ ℝ (Fin 2 → ℝ)

private def coord (v : Fin 2 → ℝ) : ℂ := ⟨v 1, v 0⟩

private theorem coord_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : coord v ≠ 0 := by
  intro h
  apply hv
  funext j
  fin_cases j
  · exact congrArg Complex.im h
  · exact congrArg Complex.re h

private theorem coord_smul (t : ℝ) (v : Fin 2 → ℝ) : coord (t • v) = t * coord v := by
  apply Complex.ext <;> simp [coord, mul_re, mul_im]

/-- The projective column `[x:y]` maps to `(y + ix)/(y - ix)`. `db: net-cayley` -/
private noncomputable def projectiveCayley : RP → Circle :=
  Projectivization.lift (fun v ↦ ⟨coord v / conj (coord v), by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (coord_ne_zero v.property))]⟩)
    (by
      intro v w t h
      apply Subtype.ext
      change coord v / conj (coord v) = coord w / conj (coord w)
      have ht : t ≠ 0 := by rintro rfl; exact v.property (by simpa using h)
      rw [h, coord_smul, map_mul, conj_ofReal, mul_div_mul_left _ _ (ofReal_ne_zero.mpr ht)])

variable (v : Fin 2 → ℝ) (hv : v ≠ 0) in
/-- The homogeneous Cayley formula. `db: net-cayley` -/
private theorem projectiveCayley_mk :
    (projectiveCayley (Projectivization.mk ℝ v hv) : ℂ) = coord v / conj (coord v) := by
  rfl

/-- Continuity of the homogeneous Cayley formula on the projective quotient. `db: net-cayley` -/
private theorem continuous_projectiveCayley : Continuous projectiveCayley := by
  rw [Projectivization.continuous_iff]
  apply Continuous.subtype_mk
  change Continuous fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ coord v / conj (coord v)
  have hc : Continuous fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ coord v := by
    change Continuous (fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦
      Complex.equivRealProdCLM.symm (v.val 1, v.val 0))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_apply 1).comp continuous_subtype_val).prodMk
        ((continuous_apply 0).comp continuous_subtype_val))
  exact hc.div (continuous_conj.comp hc) fun v ↦ (map_ne_zero conj).mpr (coord_ne_zero v.property)

/-- Continuous projective coordinates on the compactified real line. `db: net-cayley` -/
theorem continuous_projectiveCoordinates :
    Continuous (OnePoint.equivProjectivization ℝ) := by
  rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop,
    tendsto_sup]
  have hc : Continuous (fun t : ℝ ↦ Projectivization.mk ℝ ![1, t] (by simp)) :=
    Projectivization.continuous_mk (by fun_prop) _
  have aux {l : Filter ℝ} (ht : Tendsto (fun t : ℝ ↦ t⁻¹) l (𝓝 0))
      (hne : ∀ᶠ t in l, t ≠ 0) :
      Tendsto (fun t : ℝ ↦ OnePoint.equivProjectivization ℝ t) l
        (𝓝 (OnePoint.equivProjectivization ℝ ∞)) := by
    refine ((hc.tendsto 0).comp ht).congr' ?_
    filter_upwards [hne] with t ht
    simp only [Function.comp_apply, equivProjectivization_apply_coe,
      Projectivization.mk_eq_mk_iff']
    refine ⟨t⁻¹, ?_⟩
    ext j
    fin_cases j <;> simp [ht]
  exact ⟨⟨aux tendsto_inv_atBot_zero (eventually_lt_atBot 0 |>.mono fun _ h ↦ h.ne),
    aux tendsto_inv_atTop_zero (eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne')⟩,
    Projectivization.continuous_mk (by fun_prop) _⟩

private noncomputable def cayleyFun (p : OnePoint ℝ) : Circle :=
  projectiveCayley (OnePoint.equivProjectivization ℝ p)

private theorem cayleyFun_infty : (cayleyFun ∞ : ℂ) = -1 := by
  rw [cayleyFun, equivProjectivization_apply_infinity, projectiveCayley_mk]
  change I / conj I = -1
  simp [I_ne_zero]

private theorem cayleyFun_coe (x : ℝ) : (cayleyFun x : ℂ) =
    Complex.mk 1 x / Complex.mk 1 (-x) := by
  rw [cayleyFun, equivProjectivization_apply_coe, projectiveCayley_mk]
  rfl

private theorem cayleyFun_injective : Injective cayleyFun := by
  have hn (x : ℝ) : Complex.mk 1 (-x) ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  have hi (x : ℝ) : (cayleyFun x : ℂ) ≠ -1 := by
    rw [cayleyFun_coe, ne_eq, div_eq_iff (hn x)]
    intro h
    have hh := congrArg Complex.re h
    norm_num [Complex.mul_re] at hh
  intro p q h
  have h' := congrArg Subtype.val h
  induction p using OnePoint.rec <;> induction q using OnePoint.rec
  · rfl
  · rw [cayleyFun_infty] at h'
    exact (hi _ h'.symm).elim
  · rw [cayleyFun_infty] at h'
    exact (hi _ h').elim
  · rw [cayleyFun_coe, cayleyFun_coe, div_eq_div_iff (hn _) (hn _)] at h'
    have hh := congrArg Complex.im h'
    simp [Complex.mul_im] at hh
    congr 1
    linarith

private theorem cayleyFun_surjective : Surjective cayleyFun := by
  intro z
  let w := Circle.exp (Complex.arg z / 2)
  have hw : w * w = z := by rw [← Circle.exp_add, add_halves, Circle.exp_arg]
  let v : Fin 2 → ℝ := ![(w : ℂ).im, (w : ℂ).re]
  have hs : coord v = w := by apply Complex.ext <;> rfl
  have hv : v ≠ 0 := by
    intro h
    apply w.coe_ne_zero
    rw [← hs, h]
    rfl
  refine ⟨(OnePoint.equivProjectivization ℝ).symm (Projectivization.mk ℝ v hv), ?_⟩
  apply Subtype.ext
  rw [cayleyFun, Equiv.apply_symm_apply, projectiveCayley_mk, hs,
    ← Circle.coe_inv_eq_conj, Circle.coe_inv,
    div_inv_eq_mul, ← Circle.coe_mul, hw]

/-- The inverse Cayley coordinate from the compactified real line to the unit circle.
`db: net-cayley` -/
@[no_expose] noncomputable def netCayley : OnePoint ℝ ≃ₜ Circle :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective cayleyFun ⟨cayleyFun_injective, cayleyFun_surjective⟩)
    (continuous_projectiveCayley.comp continuous_projectiveCoordinates)

/-- The finite Cayley coordinate. `db: net-cayley` -/
theorem netCayley_coe (x : ℝ) : (netCayley x : ℂ) = (1 + x * I) / (1 - x * I) := by
  rw [show (netCayley x : ℂ) = (cayleyFun x : ℂ) from rfl, cayleyFun_coe]
  congr 1 <;> apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- Infinity is the point `-1` in the circle coordinate. `db: net-cayley` -/
@[simp] theorem netCayley_infty : netCayley ∞ = -1 := Subtype.ext cayleyFun_infty

/-- Compatibility of the affine and homogeneous formulas. `db: net-cayley` -/
theorem netCayley_projective_mk (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    (netCayley ((OnePoint.equivProjectivization ℝ).symm (Projectivization.mk ℝ v hv)) : ℂ) =
      Complex.mk (v 1) (v 0) / Complex.mk (v 1) (-v 0) := by
  change (cayleyFun _ : ℂ) = _
  rw [cayleyFun, Equiv.apply_symm_apply, projectiveCayley_mk]
  rfl

/-- The projective quotient has continuous affine coordinates in the compactification topology.
`db: net-cayley` -/
theorem continuous_projectiveCoordinates_symm :
    Continuous (OnePoint.equivProjectivization ℝ).symm := by
  convert netCayley.symm.continuous.comp continuous_projectiveCayley using 1
  funext x
  apply netCayley.injective
  change projectiveCayley (OnePoint.equivProjectivization ℝ
    ((OnePoint.equivProjectivization ℝ).symm x)) = netCayley (netCayley.symm (projectiveCayley x))
  rw [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]

end CftAnyons
