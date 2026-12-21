/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Cylinder
public import CftAnyons.Defs.LiftedMobius
import CftAnyons.ForMathlib.CircleLift

/-! # Möbius lifts on the line and on lifted diamonds -/

@[expose] public section

open Function OnePoint Set Filter Topology

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ
local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ

private noncomputable def circleAction (g : PSL) : Circle ≃ₜ Circle :=
  (netCayley.symm.trans
    { toEquiv := MulAction.toPerm g
      continuous_toFun := continuous_mobius_smul g
      continuous_invFun := continuous_mobius_smul g⁻¹ }).trans netCayley

private theorem rot_exp (t θ : ℝ) :
    Circle.exp (θ + t) = netCayley (mobiusRot t • netCayley.symm (Circle.exp θ)) := by
  rw [netCayley_rot_smul, Homeomorph.apply_symm_apply, Circle.exp_add, mul_comm]

private theorem cayley_zero : netCayley (↑(0 : ℝ)) = 1 := by
  apply Circle.ext
  simp [netCayley_coe]

private theorem cayley_im_pos {x : ℝ} (hx : 0 < x) :
    0 < (netCayley (↑x) : ℂ).im := by
  rw [netCayley_coe, Complex.div_im, ← sub_div]
  apply div_pos
  · simp [Complex.mul_im, Complex.mul_re]
    linarith
  · rw [Complex.normSq_pos]
    intro he
    simpa [Complex.mul_re] using congrArg Complex.re he

-- After normalizing the output at angle zero, the projective action fixes the origin.
-- Its matrix is triangular there, with diagonal entries of the same sign.
private theorem strictMono_of_lift {φ : ℝ → ℝ} (hc : Continuous φ) (g : PSL)
    (he : ∀ θ, Circle.exp (φ θ) = circleAction g (Circle.exp θ))
    (hi : Injective φ) : StrictMono φ := by
  rcases hc.strictMono_of_inj hi with hm | ha
  · exact hm
  exfalso
  let ψ : ℝ → ℝ := fun θ ↦ φ θ - φ 0
  let h : PSL := mobiusRot (-φ 0) * g
  have heψ (θ : ℝ) :
      Circle.exp (ψ θ) = netCayley (h • netCayley.symm (Circle.exp θ)) := by
    change Circle.exp (φ θ + -φ 0) = _
    rw [rot_exp, he, mul_smul]
    change netCayley (mobiusRot (-φ 0) • netCayley.symm
      (netCayley (g • netCayley.symm (Circle.exp θ)))) = _
    rw [Homeomorph.symm_apply_apply]
  have hfix : h • (↑(0 : ℝ) : OnePoint ℝ) = ↑(0 : ℝ) := by
    apply netCayley.injective
    simpa [ψ, ← cayley_zero] using (heψ 0).symm
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective h
  change (A : PSL) = h at hA
  rw [← hA, mobius_mk_smul_coe] at hfix
  have hd : A 1 1 ≠ 0 := by
    intro hd
    simp [hd] at hfix
  have hb : A 0 1 = 0 := by
    simpa [hd] using hfix
  have hdet : A 0 0 * A 1 1 = 1 := by
    have hdA : Matrix.det (A : Matrix (Fin 2) (Fin 2) ℝ) = 1 := A.property
    rwa [Matrix.det_fin_two, hb, zero_mul, sub_zero] at hdA
  let u (x : ℝ) : ℝ := Complex.arg (netCayley (↑x) : ℂ)
  have hu₀ : u 0 = 0 := by simp [u, cayley_zero]
  have hu : ContinuousAt u 0 := by
    have hcayley : Continuous (fun x : ℝ ↦ (netCayley (↑x) : ℂ)) :=
      continuous_subtype_val.comp (netCayley.continuous.comp OnePoint.continuous_coe)
    exact (Complex.continuousAt_arg (by simp [cayley_zero])).comp_of_eq
      hcayley.continuousAt rfl
  have hψc : Continuous ψ := hc.sub continuous_const
  have hψ₀ : ψ 0 = 0 := sub_self _
  have hangle : ∀ᶠ x in 𝓝 (0 : ℝ), -Real.pi < ψ (u x) := by
    refine continuousAt_const.eventually_lt (hψc.continuousAt.comp hu) ?_
    simpa [Function.comp_def, hu₀, hψ₀] using Real.pi_pos
  have hden : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < A 0 0 * (A 1 0 * x + A 1 1) := by
    have hcden : Continuous fun x : ℝ ↦ A 0 0 * (A 1 0 * x + A 1 1) := by fun_prop
    exact continuousAt_const.eventually_lt hcden.continuousAt (by simp [hdet])
  obtain ⟨x, hx, hxangle, hxden⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    (hangle.and hden)).exists
  have hue : Circle.exp (u x) = netCayley (↑x) := Circle.exp_arg _
  have hupos : 0 < u x := by
    apply lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (cayley_im_pos hx).le)
    intro eq
    have hz := congrArg (fun z : Circle ↦ (z : ℂ).im) hue
    change 0 = u x at eq
    rw [← eq, Circle.exp_zero] at hz
    exact (cayley_im_pos hx).ne' hz.symm
  have hdenne : A 1 0 * x + A 1 1 ≠ 0 := right_ne_zero_of_mul (ne_of_gt hxden)
  have hy : 0 < (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1) := by
    rw [hb, add_zero, div_pos_iff]
    rcases mul_pos_iff.mp hxden with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact Or.inl ⟨mul_pos hp hx, hq⟩
    · exact Or.inr ⟨mul_neg_of_neg_of_pos hp hx, hq⟩
  have he' := heψ (u x)
  rw [hue, Homeomorph.symm_apply_apply, ← hA, mobius_mk_smul_coe, ite_eq_right hdenne] at he'
  have him := cayley_im_pos hy
  rw [← he', Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
  exact him.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr (ha hupos)) hxangle)

/-- Möbius lifts are increasing surjections that commute with the full turn.
`module: mobius-lift.monotone` -/
theorem IsLiftedMobius.strictMono_and_periodic {φ : ℝ → ℝ} (hφ : IsLiftedMobius φ) :
    StrictMono φ ∧ Function.Surjective φ ∧ ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi := by
  obtain ⟨hc, g, hg⟩ := hφ
  have he (x : ℝ) : Circle.exp (φ x) = circleAction g (Circle.exp x) := hg x
  have hb := Circle.bijective_exp_lift (circleAction g) hc he
  have hm := strictMono_of_lift hc g he hb.injective
  exact ⟨hm, hb.surjective, Circle.exp_lift_add_two_pi (circleAction g).injective hc hm he⟩

private theorem exists_rotate_translate_to_infty_zero {z w : Circle} (hne : z ≠ w) :
    ∃ g : PSL, g • netCayley.symm z = ∞ ∧ g • netCayley.symm w = ↑(0 : ℝ) := by
  let r := mobiusRot (Complex.arg ((-1 : Circle) * z⁻¹ : Circle))
  have hz : r • netCayley.symm z = ∞ := by
    apply netCayley.injective
    dsimp only [r]
    rw [netCayley_infty, netCayley_rot_smul, Circle.exp_arg, Homeomorph.apply_symm_apply]
    simp
  have hw : r • netCayley.symm w ≠ ∞ := by
    intro hw
    exact hne (netCayley.symm.injective (smul_left_cancel r (hz.trans hw.symm)))
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.mp hw
  refine ⟨mobiusTranslate (-x) * r, ?_, ?_⟩
  · simp [mul_smul, hz]
  · simp [mul_smul, ← hx]

/-- Short lifted intervals lie in a single orbit of the lifted Möbius action.
`module: mobius-lift.interval` -/
theorem exists_isLiftedMobius_image_Ioo {α β p q : ℝ} (h : α < β) (h' : β - α < 2 * Real.pi)
    (hpq : p < q) (hpq' : q - p < 2 * Real.pi) :
    ∃ φ, IsLiftedMobius φ ∧ φ '' Set.Ioo α β = Set.Ioo p q := by
  obtain ⟨g, hgα, hgβ⟩ := exists_rotate_translate_to_infty_zero
    (fun he ↦ h.ne (Circle.exp_injOn_Icc h' (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) he))
  obtain ⟨k, hkp, hkq⟩ := exists_rotate_translate_to_infty_zero
    (fun he ↦ hpq.ne (Circle.exp_injOn_Icc hpq' (left_mem_Icc.mpr hpq.le)
      (right_mem_Icc.mpr hpq.le) he))
  let F := circleAction (k⁻¹ * g)
  have hα : F (Circle.exp α) = Circle.exp p := by
    apply netCayley.symm.injective
    change netCayley.symm (netCayley ((k⁻¹ * g) • netCayley.symm (Circle.exp α))) = _
    rw [Homeomorph.symm_apply_apply, mul_smul, hgα, ← hkp, inv_smul_smul]
  have hβ : F (Circle.exp β) = Circle.exp q := by
    apply netCayley.symm.injective
    change netCayley.symm (netCayley ((k⁻¹ * g) • netCayley.symm (Circle.exp β))) = _
    rw [Homeomorph.symm_apply_apply, mul_smul, hgβ, ← hkq, inv_smul_smul]
  obtain ⟨φ, hc, hφa, he⟩ := Circle.exists_exp_lift
    ((⟨F, F.continuous⟩ : C(Circle, Circle)).comp Circle.exp) α p hα.symm
  have hφ : IsLiftedMobius φ := ⟨hc, k⁻¹ * g, he⟩
  obtain ⟨hm, _, hper⟩ := hφ.strictMono_and_periodic
  have hb_lo : p < φ β := hφa ▸ hm h
  have hb_hi : φ β < p + 2 * Real.pi := by
    have ht : β < α + 2 * Real.pi := by linarith
    simpa only [hper, hφa] using hm ht
  have hφb : φ β = q := by
    apply Circle.exp_injOn_Ico (a := p) (b := p + 2 * Real.pi) (by linarith)
      ⟨hb_lo.le, hb_hi⟩ ⟨hpq.le, by linarith⟩
    exact (he β).trans hβ
  exact ⟨φ, hφ, by rw [hc.image_Ioo_of_strictMono hm, hφa, hφb]⟩

/-- Two lifted Möbius maps send a time-zero diamond onto any short box.
`module: mobius-lift.pair` -/
theorem exists_liftedMobius_pair_image_timeZeroDiamond {α β pR qR pL qL : ℝ} (h : α < β)
    (h' : β - α < 2 * Real.pi) (hR : pR < qR)
    (hR' : qR - pR < 2 * Real.pi) (hL : pL < qL) (hL' : qL - pL < 2 * Real.pi) :
    ∃ φR φL, IsLiftedMobius φR ∧ IsLiftedMobius φL ∧
      Prod.map φR φL '' timeZeroDiamond α β = Set.Ioo pR qR ×ˢ Set.Ioo pL qL := by
  obtain ⟨φR, hφR, heR⟩ := exists_isLiftedMobius_image_Ioo (neg_lt_neg h) (by linarith) hR hR'
  obtain ⟨φL, hφL, heL⟩ := exists_isLiftedMobius_image_Ioo h h' hL hL'
  refine ⟨φR, φL, hφR, hφL, ?_⟩
  change (fun x : ℝ × ℝ ↦ (φR x.1, φL x.2)) '' (Ioo (-β) (-α) ×ˢ Ioo α β) = _
  rw [← prod_image_image_eq, heR, heL]

/-- The identity on angles lifts the identity Möbius map. `module: mobius-lift.id` -/
theorem isLiftedMobius_id : IsLiftedMobius id := by
  exact ⟨continuous_id, 1, fun θ ↦ by simp⟩

/-- An angle translation lifts the rotation by the same angle. `module: mobius-lift.translate` -/
theorem isLiftedMobius_add (t : ℝ) :
    IsLiftedMobius (· + t) ∧
      ∀ θ, Circle.exp (θ + t) = netCayley (mobiusRot t • netCayley.symm (Circle.exp θ)) :=
  ⟨⟨continuous_id.add continuous_const, mobiusRot t, rot_exp t⟩, rot_exp t⟩

end CftAnyons
