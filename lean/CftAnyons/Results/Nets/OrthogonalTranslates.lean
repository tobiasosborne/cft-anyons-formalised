/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import CftAnyons.ForMathlib.CfcInverseSqrt
import CftAnyons.ForMathlib.StarProjectionSeparation
import CftAnyons.ForMathlib.VonNeumannAlgebraCut
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# An operator with orthogonal translates under a finite group

Let a finite group `G` of unitaries normalise a von Neumann algebra `M`. A unitary that moves some
element of `M` moves a nonzero projection `f` of `M` so far that `‖f * (u * f * star u)‖ < 1`. If
these norms are smaller than `1 / |G|` for all `u ≠ 1` in `G`, then `f` is `star ψ * ψ` for some
`ψ` in `M` whose translates `u * ψ * star u` have mutually orthogonal ranges.

For the first statement take a positive `b` in `M` that is larger than its translate on the range of
a projection, and cut once more near the top of `b`. For the second one, the translates of `f` are
independent, `0` is isolated in the spectrum of their sum `q`, and `ψ = q ^ (-1/2) * f`.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### A projection that is moved far away -/

omit [CompleteSpace H] in
private theorem reApplyInnerSelf_le (T : H →L[ℂ] H) (ξ : H) :
    T.reApplyInnerSelf ξ ≤ ‖T‖ * ‖ξ‖ ^ 2 := by
  calc _ ≤ ‖T ξ‖ * ‖ξ‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖T‖ * ‖ξ‖ * ‖ξ‖ := by gcongr; exact T.le_opNorm ξ
    _ = _ := by ring

private theorem reApplyInnerSelf_conj (u : unitary (H →L[ℂ] H)) (a : H →L[ℂ] H) (ξ : H) :
    (Unitary.conjStarAlgAut ℂ _ u a).reApplyInnerSelf ξ =
      a.reApplyInnerSelf (star (u : H →L[ℂ] H) ξ) := by
  rw [Unitary.conjStarAlgAut_apply, reApplyInnerSelf_apply, reApplyInnerSelf_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]

/-- A unitary that moves an element of `M` moves a positive one and makes it smaller somewhere. -/
private theorem exists_nonneg_sub_conj {M : VonNeumannAlgebra H} {u : unitary (H →L[ℂ] H)}
    (hne : ∃ a ∈ M, Unitary.conjStarAlgAut ℂ _ u a ≠ a) :
    ∃ b ∈ M, 0 ≤ b ∧ ∃ ζ, 0 < (b - Unitary.conjStarAlgAut ℂ _ u b).reApplyInnerSelf ζ := by
  set θ := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u
  -- a self-adjoint element is moved
  obtain ⟨a, haM, ha, hne⟩ : ∃ a ∈ M, IsSelfAdjoint a ∧ θ a ≠ a := by
    by_contra! h
    obtain ⟨a, haM, hne⟩ := hne
    have h₁ := h (a + star a) (add_mem haM (star_mem haM)) (.add_star_self a)
    have h₂ := h (Complex.I • (a - star a))
      (M.toStarSubalgebra.smul_mem (sub_mem haM (star_mem haM)) _) (by
        rw [IsSelfAdjoint, star_smul, star_sub, star_star, ← neg_sub a, smul_neg, ← neg_smul]
        simp)
    have ha : a = (1 / 2 : ℂ) • ((a + star a) - Complex.I • Complex.I • (a - star a)) := by
      rw [smul_smul, Complex.I_mul_I]
      module
    apply hne
    conv_lhs => rw [ha]
    rw [map_smul, map_sub, map_smul, h₁, h₂, ← ha]
  -- up to its sign it becomes smaller somewhere
  obtain ⟨a, haM, ha, ζ, hζ⟩ :
      ∃ a ∈ M, IsSelfAdjoint a ∧ ∃ ζ, 0 < (a - θ a).reApplyInnerSelf ζ := by
    by_contra! h
    refine hne (le_antisymm ?_ ?_)
    · rw [← sub_nonneg, nonneg_iff_isPositive, isPositive_def']
      refine ⟨ha.sub (ha.map θ), fun ζ ↦ ?_⟩
      have := h (-a) (neg_mem haM) ha.neg ζ
      rw [map_neg, ← neg_sub', reApplyInnerSelf_apply, neg_apply, inner_neg_left, map_neg] at this
      exact neg_nonpos.1 this
    · rw [← sub_nonneg, nonneg_iff_isPositive, isPositive_def']
      refine ⟨(ha.map θ).sub ha, fun ζ ↦ ?_⟩
      have := h a haM ha ζ
      rw [← neg_sub, reApplyInnerSelf_apply, neg_apply, inner_neg_left, map_neg] at this
      exact neg_nonpos.1 this
  refine ⟨((‖a‖ : ℝ) : ℂ) • 1 + a,
    add_mem (M.toStarSubalgebra.smul_mem (one_mem M) _) haM, ?_, ζ, ?_⟩
  · have := ha.neg_algebraMap_norm_le_self
    rw [neg_le_iff_add_nonneg', Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] at this
    exact this
  · rwa [map_add, map_smul, map_one, add_sub_add_left_eq_sub]

/-- Let `M` be a von Neumann algebra and `u` a unitary with `u * a * star u` in `M` for all `a` in
`M`, and different from `a` for some `a`. Then `M` contains a projection `f ≠ 0` with
`‖f * (u * f * star u)‖ < 1`. `module: orthogonal-translates.projection` -/
theorem VonNeumannAlgebra.exists_isStarProjection_norm_mul_conj_lt_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H)
    (u : unitary (H →L[ℂ] H))
    (hu : ∀ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ M)
    (hne : ∃ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ≠ a) :
    ∃ f ∈ M, IsStarProjection f ∧ f ≠ 0 ∧
      ‖f * ((u : H →L[ℂ] H) * f * star (u : H →L[ℂ] H))‖ < 1 := by
  obtain ⟨b, hbM, hb, ζ, hζ⟩ := exists_nonneg_sub_conj (M := M) (u := u) hne
  simp only [← Unitary.conjStarAlgAut_apply (S := ℂ)] at hu ⊢
  set θ := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u
  have hθb : 0 ≤ θ b := map_nonneg θ hb
  -- on the range of `f`, `b` is larger than its translate
  have hζ₀ : ζ ≠ 0 := by
    rintro rfl
    simp [reApplyInnerSelf_apply] at hζ
  have hζ₁ : 0 < ‖ζ‖ ^ 2 := by positivity
  obtain ⟨δ, hδ, hδζ⟩ : ∃ δ, 0 < δ ∧ δ * ‖ζ‖ ^ 2 < (b - θ b).reApplyInnerSelf ζ := by
    refine ⟨(b - θ b).reApplyInnerSelf ζ / (2 * ‖ζ‖ ^ 2), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hζ hζ₁]
  obtain ⟨f, hfM, hf, hf₀, hfδ, -⟩ := M.exists_isStarProjection_le_inner
    (sub_mem hbM (hu b hbM)) (hb.isSelfAdjoint.sub hθb.isSelfAdjoint) hδ hδζ
  have hfδ' {ξ : H} (hξ : f ξ = ξ) :
      (θ b).reApplyInnerSelf ξ + δ * ‖ξ‖ ^ 2 ≤ b.reApplyInnerSelf ξ := by
    have := hfδ ξ hξ
    rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub] at this
    simp only [reApplyInnerSelf_apply]
    linarith
  -- on the range of `g`, `b` is close to its maximum `t` on the range of `f`
  let y := f * b * f
  have hyM : y ∈ M := mul_mem (mul_mem hfM hbM) hfM
  have hy : 0 ≤ y := by
    simpa only [y, hf.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hb f
  have hyb {ξ : H} (hξ : f ξ = ξ) : y.reApplyInnerSelf ξ = b.reApplyInnerSelf ξ := by
    simp only [reApplyInnerSelf_apply, y, mul_apply_eq_comp, hξ, hf.inner_apply_left]
  set t := ‖y‖
  have ht : δ ≤ t := by
    obtain ⟨η, hη⟩ := DFunLike.ne_iff.1 hf₀
    have h₁ := hfδ' (hf.apply_apply η)
    have h₂ := (nonneg_iff_isPositive.1 hθb).re_inner_nonneg_left (f η)
    have h₃ := reApplyInnerSelf_le y (f η)
    rw [hyb (hf.apply_apply η)] at h₃
    rw [← reApplyInnerSelf_apply] at h₂
    have h₄ : 0 < ‖f η‖ ^ 2 := by
      have : f η ≠ 0 := hη
      positivity
    exact le_of_mul_le_mul_right (by linarith) h₄
  obtain ⟨ζ', hζ'⟩ : ∃ ζ', (t - δ / 2) * ‖ζ'‖ ^ 2 < y.reApplyInnerSelf ζ' := by
    by_contra! h
    have := le_algebraMap_of_reApplyInnerSelf_le hy.isSelfAdjoint h
    have := (CStarAlgebra.norm_le_iff_le_algebraMap y (by linarith) hy).2 this
    linarith
  obtain ⟨g, hgM, hg, hg₀, hgt, hgf⟩ := M.exists_isStarProjection_le_inner hyM hy.isSelfAdjoint
    (by linarith) hζ'
  have hfg (ξ : H) : f (g ξ) = g ξ := by
    have := hgf (1 - f) (by simp only [y, ← mul_assoc, hf.one_sub_mul_self, zero_mul])
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact congr($this.symm ξ)
  -- the ranges of `g` and `θ g` are apart
  have hκ (ξ : H) : δ / 2 * ‖g ξ‖ ≤ (t - δ / 2 + 2 * ‖b‖) * ‖g ξ - θ g (g ξ)‖ := by
    have h := (hg.map θ).mul_norm_le_norm_sub hθb (r := t - δ) (s := t - δ / 2) (by linarith)
      (ξ := g ξ) ?_ ?_
    · rw [StarAlgEquiv.norm_map θ b] at h
      convert h using 2
      ring
    · have h₁ := hfδ' (hfg ξ)
      have h₂ := reApplyInnerSelf_le y (g ξ)
      rw [hyb (hfg ξ)] at h₂
      linarith
    · have h₁ : star (u : H →L[ℂ] H) (θ g (g ξ)) = g (star (u : H →L[ℂ] H) (g ξ)) := by
        change _ = ((g * star (u : H →L[ℂ] H)) : H →L[ℂ] H) (g ξ)
        rw [Unitary.conjStarAlgAut_apply, ← mul_apply_eq_comp, ← mul_assoc, ← mul_assoc,
          Unitary.coe_star_mul_self, one_mul]
      rw [reApplyInnerSelf_conj, h₁, ← hyb (hfg _)]
      refine le_trans (le_of_eq ?_) (hgt _ (hg.apply_apply _))
      rw [← h₁, show ‖star (u : H →L[ℂ] H) (θ g (g ξ))‖ = ‖θ g (g ξ)‖ from
        Unitary.norm_map (star u) _]
  set L := t - δ / 2 + 2 * ‖b‖
  have hL : δ / 2 ≤ L := by
    simp only [L]
    linarith [norm_nonneg b]
  have hL₀ : 0 < L := by linarith
  let κ := δ / 2 / L
  have hκ₀ : 0 < κ := by positivity
  have hκ₁ : κ ≤ 1 := (div_le_one hL₀).2 hL
  have hθg : ‖θ g * g‖ ≤ √(1 - κ ^ 2) := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun ξ ↦ ?_
    have h₁ : κ * ‖g ξ‖ ≤ ‖g ξ - θ g (g ξ)‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL₀, mul_comm _ L]
      exact hκ ξ
    have h₂ := (hg.map θ).norm_sq_add_norm_sub_sq (g ξ)
    have h₃ : (κ * ‖g ξ‖) ^ 2 ≤ ‖g ξ - θ g (g ξ)‖ ^ 2 := by gcongr
    have h₄ : ‖g ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [hg.norm_sq_add_norm_sub_sq ξ]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h₅ : 0 ≤ 1 - κ ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt h₅, mul_apply_eq_comp]
    rw [mul_pow] at h₃
    linarith [mul_le_mul_of_nonneg_left h₄ h₅]
  refine ⟨g, hgM, hg, hg₀, ?_⟩
  rw [← norm_star, star_mul, hg.isSelfAdjoint.star_eq, (hg.map θ).isSelfAdjoint.star_eq]
  refine hθg.trans_lt ((Real.sqrt_lt' one_pos).2 ?_)
  nlinarith

/-! ### Correction to orthogonal translates -/

/-- Let a finite group `G` of unitaries normalise the von Neumann algebra `M`, and let `f` in `M` be
a projection with `|G| * ‖f * (u * f * star u)‖ < 1` for all `u ≠ 1` in `G`. Then
`f = star ψ * ψ` for some `ψ` in `M` with `star ψ * (u * ψ * star u) = 0` for all `u ≠ 1` in `G`.
`module: orthogonal-translates.correct` -/
theorem VonNeumannAlgebra.exists_orthogonal_translates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H)
    (G : Subgroup (unitary (H →L[ℂ] H))) [Finite G]
    (hG : ∀ u ∈ G, ∀ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ M)
    {f : H →L[ℂ] H} (hf : f ∈ M) (hf' : IsStarProjection f)
    (hsmall : ∀ u ∈ G, u ≠ 1 →
      Nat.card G * ‖f * ((u : H →L[ℂ] H) * f * star (u : H →L[ℂ] H))‖ < 1) :
    ∃ ψ ∈ M, star ψ * ψ = f ∧ ∀ u ∈ G, u ≠ 1 →
      star ψ * ((u : H →L[ℂ] H) * ψ * star (u : H →L[ℂ] H)) = 0 := by
  classical
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hsmall
  simp only [← Unitary.conjStarAlgAut_apply (S := ℂ)] at hG hsmall ⊢
  let θ := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H)
  let p (u : G) : H →L[ℂ] H := θ u f
  have hp (u : G) : IsStarProjection (p u) := hf'.map (θ u)
  have hθp (u v : G) : θ u (p v) = p (u * v) := by
    simp only [p, Subgroup.coe_mul, map_mul, StarAlgEquiv.mul_apply]
  have hp₁ : p 1 = f := by simp [p]
  -- one bound for all products
  obtain ⟨ε, hε, hεG, hεp⟩ : ∃ ε : ℝ, 0 ≤ ε ∧ Fintype.card G * ε < 1 ∧
      ∀ u : G, u ≠ 1 → ‖f * p u‖ ≤ ε := by
    obtain ⟨w, hw⟩ := Finite.exists_max fun u : G ↦ if u = 1 then 0 else ‖f * p u‖
    refine ⟨if w = 1 then 0 else ‖f * p w‖, by positivity, ?_, fun u hu ↦ ?_⟩
    · split_ifs with h
      · simp
      · exact hsmall w w.2 (by simpa using h)
    · simpa only [hu, ite_false] using hw u
  have hpp (u v : G) (huv : u ≠ v) : ‖p u * p v‖ ≤ ε := by
    have h : p u * p v = θ u (f * p (u⁻¹ * v)) := by
      rw [map_mul, hθp, mul_inv_cancel_left]
    rw [h, StarAlgEquiv.norm_map]
    exact hεp _ fun h ↦ huv (inv_mul_eq_one.1 h)
  -- the sum of the translates and its inverse square root
  let q := ∑ u, p u
  have hqM : q ∈ M := sum_mem fun u _ ↦ hG u u.2 f hf
  have hq : 0 ≤ q := Finset.sum_nonneg fun u _ ↦ (hp u).nonneg
  have hθq (u : G) : θ u q = q := by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun v ↦ hθp u v
  obtain ⟨φ, hφ⟩ := exists_mul_cfc_mul_self_mul_eq hq (sub_pos.2 hεG)
    (IsStarProjection.smul_sum_le_sum_mul_sum hp hε hpp)
  have hTM : cfc φ q ∈ M := M.cfc_real_mem φ hqM
  have hT : IsSelfAdjoint (cfc φ q) := cfc_predicate φ q
  have hθT (u : G) : θ u (cfc φ q) = cfc φ q := by
    have h : Commute q ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
      have h := hθq u
      rw [Unitary.conjStarAlgAut_apply] at h
      rw [commute_iff_eq]
      conv_lhs => rw [← h]
      rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
    rw [Unitary.conjStarAlgAut_apply, ← (h.cfc_real φ).eq, mul_assoc,
      Unitary.mul_star_self_of_mem u.1.2, mul_one]
  generalize cfc φ q = T at hφ hTM hT hθT
  have hpTp (u : G) : f * (T * T) * p u = if 1 = u then p u else 0 := by
    have := IsStarProjection.mul_mul_eq_ite hp hε hpp hεG ((hT.commute_iff hT).1 (.refl _)) hφ 1 u
    rwa [hp₁] at this
  refine ⟨T * f, mul_mem hTM hf, ?_, fun u hu hu₁ ↦ ?_⟩
  · have := hpTp 1
    rw [ite_eq_left rfl, hp₁] at this
    rwa [star_mul, hT.star_eq, hf'.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc T, ← mul_assoc]
  · have := hpTp ⟨u, hu⟩
    rw [ite_eq_right fun h ↦ hu₁ (Subtype.ext_iff.1 h).symm] at this
    rwa [map_mul, show θ u T = T from hθT ⟨u, hu⟩, star_mul, hT.star_eq,
      hf'.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc T, ← mul_assoc]

end CftAnyons
