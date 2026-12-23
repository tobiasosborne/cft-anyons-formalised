/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ModularUnitary
import CftAnyons.Defs.StripUnitaryLogit
import CftAnyons.ForMathlib.CfcLogitPower
import CftAnyons.Results.Nets.StandardSubspaceModular
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-!
# A standard subspace that the modular unitaries preserve

Let `L ⊆ K` be standard subspaces, let `P` and `Q` be the real projections onto them, with the
complex-linear parts `X` and `X₁`. If the modular unitaries of `K` preserve `L`, they commute with
`Q`, hence with `X₁`. An operator that commutes with the modular unitaries of `K` commutes with
`X`, by the identity theorem for the holomorphic function `(X (1 - X))² (X / (1 - X)) ^ (i z)`.
The relations of the linear and antilinear parts of `P` and `Q` then give `X₁ = X` and `Q = P`.
-/

@[expose] public section

open Complex Filter Set
open scoped ClosedSubmodule InnerProductSpace Topology

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The function `(w (1 - w))² (w / (1 - w)) ^ (i z)` of `w`. -/
local notation "κ[" z "]" => fun w : ℂ ↦
  (w * (1 - w)) ^ 2 * exp (I * z * (Real.log ‖w‖ - Real.log ‖1 - w‖ : ℝ))

/-- The identity theorem on the strip `|Im z| < 2`, for a function that is constant on `ℝ`. -/
private theorem eq_of_forall_real_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} (hf : DifferentiableOn ℂ f {z | |z.im| < 2}) {c : E}
    (hc : ∀ t : ℝ, f t = c) {z : ℂ} (hz : |z.im| < 2) : f z = c := by
  have ho : IsOpen {z : ℂ | |z.im| < 2} := isOpen_lt (by fun_prop) continuous_const
  have hp : IsPreconnected {z : ℂ | |z.im| < 2} := by
    have : {z : ℂ | |z.im| < 2} = {z | -2 < z.im} ∩ {z | z.im < 2} := by
      ext z
      exact abs_lt (a := z.im)
    rw [this]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have h0 : (0 : ℂ) ∈ {z : ℂ | |z.im| < 2} := by simp
  refine (hf.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := c)) hp h0 ?_ hz
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t h
      exact ofReal_ne_zero.mpr h
  exact ht.frequently (Frequently.of_forall hc)

/-- An operator that commutes with the unitaries `((1 - X) / X) ^ (i t)` commutes with `X`. -/
private theorem apply_comm_of_commute_unitaries {X A : H →L[ℂ] H} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hi : Function.Injective X) (hi' : Function.Injective (1 - X : H →L[ℂ] H))
    {D : ℝ → H →L[ℂ] H} (hD : ∀ t, D t = stripUnitary (1 - X) (-t) * stripUnitary X t)
    (hinv : ∀ t, D (-t) * D t = 1) (hA : ∀ t, Commute A (D t)) : Commute A X := by
  have hX : IsSelfAdjoint X := .of_nonneg h0
  have hY : IsSelfAdjoint (1 - X) := (IsSelfAdjoint.one _).sub hX
  have hXY : Commute X (1 - X) := (Commute.one_right X).sub_right (Commute.refl X)
  have hN := differentiableOn_cfc_logitPower h0 h1
  have hN' : DifferentiableOn ℂ (fun z : ℂ ↦ cfc κ[-z] X) {z | |z.im| < 2} :=
    hN.comp (f := fun z : ℂ ↦ -z) (by fun_prop) fun z hz ↦ by simpa using hz
  have hreal (t : ℝ) : cfc κ[(t : ℂ)] X * A * cfc κ[-(t : ℂ)] X =
      (X * (1 - X)) ^ 2 * A * (X * (1 - X)) ^ 2 := by
    have e1 : cfc κ[(t : ℂ)] X = (X * (1 - X)) ^ 2 * D (-t) := by
      rw [cfc_logitPower_eq_mul_stripUnitary hX hi hi', hD, neg_neg]
    have e2 : cfc κ[-(t : ℂ)] X = D t * (X * (1 - X)) ^ 2 := by
      have := cfc_logitPower_eq_stripUnitary_mul hX.isStarNormal (-t)
      rwa [ofReal_neg, neg_neg, ← hD] at this
    calc _ = (X * (1 - X)) ^ 2 * (D (-t) * (A * D t)) * (X * (1 - X)) ^ 2 := by
          rw [e1, e2]
          simp only [mul_assoc]
      _ = _ := by rw [(hA t).eq, ← mul_assoc (D (-t)), hinv, one_mul]
  have key := eq_of_forall_real_eq (f := fun z ↦ cfc κ[z] X * A * cfc κ[-z] X)
    ((hN.mul_const A).mul hN') hreal (z := I) (by simp)
  rw [cfc_logitPower_I h0 h1, cfc_logitPower_neg_I h0 h1] at key
  set Y := 1 - X with hYdef
  have hl : Function.Injective (X * Y ^ 2 : H →L[ℂ] H) := by
    rw [sq]
    exact hi.comp (hi'.comp hi')
  have hr : DenseRange (X ^ 2 * Y : H →L[ℂ] H) := by
    refine ((IsSelfAdjoint.commute_iff (hX.pow 2) hY).mp
      (hXY.pow_left 2)).denseRange_of_injective ?_
    rw [sq]
    exact (hi.comp hi).comp hi'
  have hYAX : Y * A * X = X * A * Y := by
    have h1 : (X * Y) ^ 2 = X * Y ^ 2 * X := by
      rw [mul_assoc, ← (hXY.pow_right 2).eq, ← mul_assoc, ← sq, hXY.mul_pow]
    have h2 : (X * Y) ^ 2 = Y * (X ^ 2 * Y) := by
      rw [← mul_assoc, ← (hXY.pow_left 2).eq, mul_assoc, ← sq, hXY.mul_pow]
    have h : X * Y ^ 2 * (Y * A * X) * (X ^ 2 * Y) = X * Y ^ 2 * (X * A * Y) * (X ^ 2 * Y) := by
      calc _ = X * Y ^ 3 * A * (X ^ 3 * Y) := by
            rw [pow_succ Y 2, pow_succ' X 2]
            simp only [mul_assoc]
        _ = X * Y ^ 2 * X * A * (Y * (X ^ 2 * Y)) :=
          key.trans (congrArg₂ (fun S T ↦ S * A * T) h1 h2)
        _ = _ := by simp only [mul_assoc]
    apply DFunLike.ext'
    apply Continuous.ext_on hr (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    rintro _ ⟨v, rfl⟩
    exact hl (DFunLike.congr_fun h v)
  rw [hYdef, sub_mul, sub_mul, one_mul, mul_sub, mul_one] at hYAX
  exact sub_left_inj.mp hYAX

omit [CompleteSpace H] in
/-- Equal sums of a map that commutes with `i` and a map that anticommutes with `i` have equal
summands. -/
private theorem eq_of_add_eq {S S' T T' : H → H} (hS : ∀ x, S (I • x) = I • S x)
    (hT : ∀ x, T (I • x) = I • T x) (hS' : ∀ x, S' (I • x) = -(I • S' x))
    (hT' : ∀ x, T' (I • x) = -(I • T' x)) (h : ∀ x, S x + S' x = T x + T' x) (x : H) :
    S x = T x ∧ S' x = T' x := by
  have h1 := h (I • x)
  rw [hS, hT, hS', hT', ← smul_neg, ← smul_neg, ← smul_add, ← smul_add] at h1
  have h2 : S x + -S' x = T x + -T' x := smul_right_injective H I_ne_zero h1
  have h3 : S x = T x := by
    refine smul_right_injective H (two_ne_zero (α := ℂ)) ?_
    calc (2 : ℂ) • S x = S x + S' x + (S x + -S' x) := by module
      _ = T x + T' x + (T x + -T' x) := by rw [h x, h2]
      _ = (2 : ℂ) • T x := by module
  exact ⟨h3, add_left_cancel (h3 ▸ h x)⟩

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The linear and antilinear parts of two real projections `X + B` and `X₁ + B₁`, the second below
the first, agree if the linear parts commute. -/
private theorem parts_eq {X Y X₁ Y₁ B B₁ : H → H} (hY : ∀ x, Y x = x - X x)
    (hY₁ : ∀ x, Y₁ x = x - X₁ x) (hX : ∀ x y, X (x - y) = X x - X y)
    (hX₁ : ∀ x y, X₁ (x - y) = X₁ x - X₁ y)
    (hiY : Function.Injective Y) (hi₁ : Function.Injective X₁) (hc : ∀ x, X₁ (X x) = X (X₁ x))
    (hBX : ∀ x, B (X x) = Y (B x)) (hBY : ∀ x, B (Y x) = X (B x)) (hBB : ∀ x, B (B x) = X (Y x))
    (hBB₁ : ∀ x, B₁ (B₁ x) = X₁ (Y₁ x)) (h1 : ∀ x, B₁ (B x) = X₁ (Y x))
    (h2 : ∀ x, X₁ (B x) = B₁ (Y x)) (h3 : ∀ x, B (B₁ x) = Y (X₁ x))
    (h4 : ∀ x, B (X₁ x) = Y (B₁ x)) (x : H) : X₁ x = X x ∧ B₁ x = B x := by
  have hXY (x : H) : X (Y x) = Y (X x) := by rw [hY, hY, hX]
  have hYX₁ (x : H) : Y (X₁ x) = X₁ (Y x) := by rw [hY, hY, hX₁, hc]
  have hB (x : H) : B₁ (X (Y x)) = X (Y (B₁ x)) := by
    calc B₁ (X (Y x)) = X₁ (Y (B x)) := by rw [hXY, ← h2, hBX]
      _ = Y (B₁ (Y x)) := by rw [← hYX₁, h2]
      _ = X (Y (B₁ x)) := by rw [← h4, ← hYX₁, hBY, h4]
  have hX₁X (x : H) : X₁ x = X x := by
    have h : X₁ (Y (Y (X₁ x))) = X₁ (Y (X (Y₁ x))) := by
      calc X₁ (Y (Y (X₁ x))) = B₁ (B (B (B₁ x))) := by rw [h1, h3]
        _ = X (Y (X₁ (Y₁ x))) := by rw [hBB, hB, hBB₁]
        _ = X₁ (Y (X (Y₁ x))) := by rw [hYX₁, ← hc, hXY]
    have h' := hiY (hi₁ h)
    rw [hY, hY₁, hX] at h'
    exact sub_left_inj.mp h'
  exact ⟨hX₁X x, hiY (by rw [← h4, hX₁X, hBX])⟩

/-- **An invariant standard subspace is everything.** A standard subspace of `K` that the modular
unitaries of `K` preserve is `K`. `module: invariant-standard-subspace.main` -/
theorem eq_of_modularUnitary_invariant {K L : StandardSubspace H}
    (hLK : L.toClosedSubmodule ≤ K.toClosedSubmodule)
    (hL : ∀ t : ℝ, ∀ x ∈ L.toClosedSubmodule, modularUnitary K t x ∈ L.toClosedSubmodule) :
    L = K := by
  obtain ⟨h0, h1, hi, hi', -, B, hP, hBX, hBB⟩ := realProjLinearPart_properties K
  obtain ⟨-, -, hi₁, -, -, B₁, hQ, -, hBB₁⟩ := realProjLinearPart_properties L
  set X := realProjLinearPart K.toClosedSubmodule with hXdef
  set X₁ := realProjLinearPart L.toClosedSubmodule with hX₁def
  set P := K.toClosedSubmodule.toSubmodule.starProjection
  set Q := L.toClosedSubmodule.toSubmodule.starProjection with hQdef
  -- the modular unitaries form a group
  have hzero : modularUnitary K 0 = 1 := by
    have h := modularUnitary_add K 0 0
    rw [add_zero] at h
    have hu := modularUnitary_mem_unitary K 0
    calc modularUnitary K 0 = star (modularUnitary K 0) *
          (modularUnitary K 0 * modularUnitary K 0) := by
          rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
      _ = 1 := by rw [← h, Unitary.star_mul_self_of_mem hu]
  have hinv (t : ℝ) : modularUnitary K (-t) * modularUnitary K t = 1 := by
    rw [← modularUnitary_add, neg_add_cancel, hzero]
  have hstar (t : ℝ) : star (modularUnitary K t) = modularUnitary K (-t) := by
    rw [← one_mul (star _), ← hinv t, mul_assoc,
      Unitary.mul_star_self_of_mem (modularUnitary_mem_unitary K t), mul_one]
  -- they commute with the projection onto `L` and its linear part
  have hDQ (t : ℝ) (x : H) : Q (modularUnitary K t x) = modularUnitary K t (Q x) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hL t _ (Submodule.starProjection_apply_mem _ x)) fun l hl ↦ ?_
    rw [← map_sub, ClosedSubmodule.inner_real_eq_re_inner,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hstar,
      ← ClosedSubmodule.inner_real_eq_re_inner]
    exact Submodule.starProjection_inner_eq_zero x _ (hL (-t) l hl)
  have hDX (t : ℝ) : Commute X₁ (modularUnitary K t) := by
    ext x
    change (2⁻¹ : ℝ) • (Q (modularUnitary K t x) - I • Q (I • modularUnitary K t x)) =
      modularUnitary K t ((2⁻¹ : ℝ) • (Q x - I • Q (I • x)))
    rw [← (modularUnitary K t).map_smul, hDQ, hDQ, ← Complex.coe_smul, ← Complex.coe_smul,
      (modularUnitary K t).map_smul, (modularUnitary K t).map_sub, (modularUnitary K t).map_smul]
  have hc := DFunLike.congr_fun
    (apply_comm_of_commute_unitaries h0 h1 hi hi' (fun _ ↦ rfl) hinv hDX).eq
  -- the linear and antilinear parts of `Q P = P Q = Q`
  have hPQ (x : H) : P (Q x) = Q x :=
    Submodule.starProjection_eq_self_iff.mpr (hLK (Submodule.starProjection_apply_mem _ x))
  have hQP (x : H) : Q (P x) = Q x :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hLK) x
  have e1 := eq_of_add_eq (S := fun x ↦ X₁ (X x) + B₁ (B x)) (S' := fun x ↦ X₁ (B x) + B₁ (X x))
    (T := X₁) (T' := B₁) (by simp) (by simp) (by simp [add_comm]) (by simp) fun x ↦ by
      rw [← hQ, ← hQP, hP, hQ, map_add, map_add]
      abel
  have e2 := eq_of_add_eq (S := fun x ↦ X (X₁ x) + B (B₁ x)) (S' := fun x ↦ X (B₁ x) + B (X₁ x))
    (T := X₁) (T' := B₁) (by simp) (by simp) (by simp [add_comm]) (by simp) fun x ↦ by
      rw [← hQ, ← hPQ, hQ, hP, map_add, map_add]
      abel
  have hall := parts_eq (X := X) (Y := (1 - X : H →L[ℂ] H)) (X₁ := X₁)
    (Y₁ := (1 - X₁ : H →L[ℂ] H)) (B := B) (B₁ := B₁) (fun _ ↦ rfl) (fun _ ↦ rfl) (map_sub X)
    (map_sub X₁) hi' hi₁ hc hBX
    (fun x ↦ by simp [hBX]) (fun x ↦ by simp [hBB]) (fun x ↦ by simp [hBB₁])
    (fun x ↦ by simpa using eq_sub_of_add_eq' (e1 x).1)
    (fun x ↦ by simpa using eq_sub_of_add_eq (e1 x).2)
    (fun x ↦ by simpa using eq_sub_of_add_eq' (e2 x).1)
    (fun x ↦ by simpa using eq_sub_of_add_eq' (e2 x).2)
  refine StandardSubspace.toClosedSubmodule_inj.mp (le_antisymm hLK fun x hx ↦ ?_)
  have hPx : P x = x := Submodule.starProjection_eq_self_iff.mpr hx
  have hQx : Q x = x := by rw [hQ, (hall x).1, (hall x).2, ← hP, hPx]
  exact Submodule.starProjection_eq_self_iff.mp hQx

end CftAnyons
