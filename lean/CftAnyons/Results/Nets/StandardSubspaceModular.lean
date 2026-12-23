/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ModularUnitary
public import CftAnyons.Results.Limits.StripGeneratorCalculus
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Calculus.DiffContOnCl

/-! # The modular unitaries of a standard subspace -/

@[expose] public section

open Complex ContinuousLinearMap
open scoped ClosedSubmodule

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (K : StandardSubspace H)

/-- The antilinear part `(P + i P i) / 2` of a real projection `P`, and its relations with the
linear part. -/
private theorem exists_antilinearPart (K : ClosedSubmodule ℝ H) :
    ∃ B : H →SL[starRingEnd ℂ] H,
      (∀ x, K.toSubmodule.starProjection x = realProjLinearPart K x + B x) ∧
      (∀ x, B (realProjLinearPart K x) = B x - realProjLinearPart K (B x)) ∧
      ∀ x, B (B x) = realProjLinearPart K x - realProjLinearPart K (realProjLinearPart K x) := by
  let P := K.toSubmodule.starProjection
  have hP (x : H) : P (P x) = P x :=
    Submodule.starProjection_eq_self_iff.mpr (K.toSubmodule.starProjection_apply_mem x)
  have hI (y : H) : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
  have hIc (r : ℝ) (y : H) : I • r • y = r • I • y := smul_comm I r y
  have hc (c : ℂ) (y : H) : c • y = c.re • y + c.im • I • y := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
  let B : H →SL[starRingEnd ℂ] H :=
    { toFun := fun x ↦ (2⁻¹ : ℝ) • (P x + I • P (I • x))
      map_add' := fun x y ↦ by simp only [smul_add, map_add]; module
      map_smul' := fun c x ↦ by
        simp only [hc, smul_add, map_add, map_smul, hIc, hI, map_neg, smul_neg, conj_re, conj_im]
        module
      cont := by fun_prop }
  have hX (x : H) : realProjLinearPart K x = (2⁻¹ : ℝ) • (P x - I • P (I • x)) := rfl
  have hB (x : H) : B x = (2⁻¹ : ℝ) • (P x + I • P (I • x)) := rfl
  refine ⟨B, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hX, hB]
    change P x = _
    module
  all_goals
    simp only [hX, hB, smul_add, smul_sub, map_add, map_sub, map_smul, hIc, hI, map_neg, hP,
      smul_neg]
    module

/-- **The algebra of the real projection onto a standard subspace.** The linear part `X` of the real
projection `P` lies between `0` and `1`, both `X` and `1 - X` are injective, and the symplectic
complement has the linear part `1 - X`. The antilinear part `B = P - X` satisfies
`B X = (1 - X) B` and `B² = X (1 - X)`. `module: standard-subspace-modular.linear_part` -/
theorem realProjLinearPart_properties :
    0 ≤ realProjLinearPart K.toClosedSubmodule ∧ realProjLinearPart K.toClosedSubmodule ≤ 1 ∧
      Function.Injective (realProjLinearPart K.toClosedSubmodule) ∧
      Function.Injective (1 - realProjLinearPart K.toClosedSubmodule : H →L[ℂ] H) ∧
      realProjLinearPart K.symplComp.toClosedSubmodule =
        1 - realProjLinearPart K.toClosedSubmodule ∧
      ∃ B : H →SL[starRingEnd ℂ] H,
        (∀ x, K.toClosedSubmodule.toSubmodule.starProjection x =
          realProjLinearPart K.toClosedSubmodule x + B x) ∧
        (∀ x, B (realProjLinearPart K.toClosedSubmodule x) =
          B x - realProjLinearPart K.toClosedSubmodule (B x)) ∧
        ∀ x, B (B x) = realProjLinearPart K.toClosedSubmodule x -
          realProjLinearPart K.toClosedSubmodule (realProjLinearPart K.toClosedSubmodule x) :=
  ⟨realProjLinearPart_nonneg _, realProjLinearPart_le_one _, realProjLinearPart_injective K,
    one_sub_realProjLinearPart_injective K, realProjLinearPart_symplComp _,
    exists_antilinearPart _⟩

/-- The strip unitaries of an injective positive contraction are a unitary group. -/
private theorem stripUnitary_group {X : H →L[ℂ] H} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hi : Function.Injective X) : (∀ t, stripUnitary X t ∈ unitary (H →L[ℂ] H)) ∧
      ∀ s t, stripUnitary X (s + t) = stripUnitary X s * stripUnitary X t :=
  have h := (stripGenerator_isSelfAdjoint X h0 h1 hi).2.2.2.2.2.2.2
  ⟨fun t ↦ (h.1 t).2.2, h.2⟩

private theorem one_sub_realProjLinearPart_nonneg :
    0 ≤ 1 - realProjLinearPart K.toClosedSubmodule :=
  sub_nonneg.mpr (realProjLinearPart_le_one _)

private theorem one_sub_realProjLinearPart_le_one :
    1 - realProjLinearPart K.toClosedSubmodule ≤ 1 :=
  sub_le_self _ (realProjLinearPart_nonneg _)

/-- The strip unitaries of `X` commute with those of `1 - X`. -/
private theorem commute_stripUnitary_stripUnitary (s t : ℝ) :
    Commute (stripUnitary (realProjLinearPart K.toClosedSubmodule) s)
      (stripUnitary (1 - realProjLinearPart K.toClosedSubmodule) t) := by
  have hX : IsSelfAdjoint (realProjLinearPart K.toClosedSubmodule) :=
    .of_nonneg (realProjLinearPart_nonneg _)
  exact commute_stripUnitary (.sub (.one _) hX) (one_sub_realProjLinearPart_injective K)
    ((Commute.one_right _).sub_right
      (commute_stripUnitary hX (realProjLinearPart_injective K) (.refl _) s).symm) t

/-- The modular unitaries commute with everything that commutes with `X`. -/
private theorem commute_modularUnitary {A : H →L[ℂ] H}
    (hA : Commute A (realProjLinearPart K.toClosedSubmodule)) (t : ℝ) :
    Commute A (modularUnitary K t) := by
  have hX : IsSelfAdjoint (realProjLinearPart K.toClosedSubmodule) :=
    .of_nonneg (realProjLinearPart_nonneg _)
  exact (commute_stripUnitary (.sub (.one _) hX) (one_sub_realProjLinearPart_injective K)
    ((Commute.one_right _).sub_right hA) _).mul_right
      (commute_stripUnitary hX (realProjLinearPart_injective K) hA t)

/-- The modular unitaries commute with the real projection. -/
private theorem starProjection_modularUnitary (t : ℝ) (x : H) :
    K.toClosedSubmodule.toSubmodule.starProjection (modularUnitary K t x) =
      modularUnitary K t (K.toClosedSubmodule.toSubmodule.starProjection x) := by
  obtain ⟨B, hP, hBX, -⟩ := exists_antilinearPart K.toClosedSubmodule
  have hX : IsSelfAdjoint (realProjLinearPart K.toClosedSubmodule) :=
    .of_nonneg (realProjLinearPart_nonneg _)
  have h1 := map_stripUnitary_of_antilinear hX (realProjLinearPart_injective K)
    (.sub (.one _) hX) B hBX t
  have h2 := map_stripUnitary_of_antilinear (.sub (.one _) hX)
    (one_sub_realProjLinearPart_injective K) hX B (fun x ↦ by
      rw [sub_apply, map_sub, hBX, one_apply_eq_self, sub_sub_cancel]) (-t)
  have hB : B (modularUnitary K t x) = modularUnitary K t (B x) := by
    rw [modularUnitary, mul_apply_eq_comp, h2, h1, neg_neg]
    exact DFunLike.congr_fun (commute_stripUnitary_stripUnitary K t (-t)).eq (B x)
  rw [hP, hP, hB, map_add]
  exact congrArg (· + _) (DFunLike.congr_fun (commute_modularUnitary K (.refl _) t).eq x)

/-- The modular unitaries are unitary. `module: standard-subspace-modular.unitary` -/
theorem modularUnitary_mem_unitary (t : ℝ) : modularUnitary K t ∈ unitary (H →L[ℂ] H) :=
  mul_mem
    ((stripUnitary_group (one_sub_realProjLinearPart_nonneg K) (one_sub_realProjLinearPart_le_one K)
      (one_sub_realProjLinearPart_injective K)).1 _)
    ((stripUnitary_group (realProjLinearPart_nonneg _) (realProjLinearPart_le_one _)
      (realProjLinearPart_injective K)).1 t)

/-- The modular unitaries form a group. `module: standard-subspace-modular.add` -/
theorem modularUnitary_add (s t : ℝ) :
    modularUnitary K (s + t) = modularUnitary K s * modularUnitary K t := by
  have hV := (stripUnitary_group (one_sub_realProjLinearPart_nonneg K)
    (one_sub_realProjLinearPart_le_one K) (one_sub_realProjLinearPart_injective K)).2
  have hU := (stripUnitary_group (realProjLinearPart_nonneg _) (realProjLinearPart_le_one _)
    (realProjLinearPart_injective K)).2
  simp only [modularUnitary]
  rw [neg_add, hV, hU, mul_assoc, mul_assoc, ← mul_assoc _ _ (stripUnitary _ t),
    (commute_stripUnitary_stripUnitary K s (-t)).eq, mul_assoc]

/-- A unitary carries modular unitaries to modular unitaries.
`module: standard-subspace-modular.conj` -/
theorem modularUnitary_conj {K L : StandardSubspace H} {W : H →L[ℂ] H}
    (hW : W ∈ unitary (H →L[ℂ] H))
    (hKL : ∀ x, W x ∈ L.toClosedSubmodule ↔ x ∈ K.toClosedSubmodule) (t : ℝ) :
    modularUnitary L t = W * modularUnitary K t * star W := by
  have hP (x : H) : L.toClosedSubmodule.toSubmodule.starProjection (W x) =
      W (K.toClosedSubmodule.toSubmodule.starProjection x) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ((hKL _).mpr (Submodule.starProjection_apply_mem _ x)) fun l hl ↦ ?_
    have hWl : W (star W l) = l := DFunLike.congr_fun (Unitary.mul_star_self_of_mem hW) l
    have hl' : star W l ∈ K.toClosedSubmodule := (hKL _).mp (by rwa [hWl])
    have h := K.toClosedSubmodule.toSubmodule.starProjection_inner_eq_zero x _ hl'
    rw [ClosedSubmodule.inner_real_eq_re_inner] at h ⊢
    rwa [← hWl, ← map_sub, ContinuousLinearMap.inner_map_map_of_mem_unitary hW]
  have hX : W * realProjLinearPart K.toClosedSubmodule =
      realProjLinearPart L.toClosedSubmodule * W := by
    ext x
    simp only [mul_apply_eq_comp, realProjLinearPart_apply, hP, ← map_smul]
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_sub, map_smul]
  have hY : W * (1 - realProjLinearPart K.toClosedSubmodule) =
      (1 - realProjLinearPart L.toClosedSubmodule) * W := by
    rw [mul_sub, sub_mul, hX, mul_one, one_mul]
  have hs (M : StandardSubspace H) : IsSelfAdjoint (realProjLinearPart M.toClosedSubmodule) :=
    .of_nonneg (realProjLinearPart_nonneg _)
  have h1 := mul_stripUnitary_of_semiconj (hs K) (realProjLinearPart_injective K) (hs L) hX t
  have h2 := mul_stripUnitary_of_semiconj (.sub (.one _) (hs K))
    (one_sub_realProjLinearPart_injective K) (.sub (.one _) (hs L)) hY (-t)
  rw [modularUnitary, modularUnitary, ← mul_assoc, h2, mul_assoc _ W, h1, mul_assoc, mul_assoc,
    Unitary.mul_star_self_of_mem hW, mul_one]

/-- **The modular unitaries preserve the standard subspace.**
`module: standard-subspace-modular.invariant` -/
theorem modularUnitary_apply_mem (t : ℝ) {x : H} (hx : x ∈ K.toClosedSubmodule) :
    modularUnitary K t x ∈ K.toClosedSubmodule := by
  rw [← ClosedSubmodule.mem_toSubmodule_iff, ← Submodule.starProjection_eq_self_iff,
    starProjection_modularUnitary, Submodule.starProjection_eq_self_iff.mpr hx]

/-- The symplectic complement has the inverse modular unitaries.
`module: standard-subspace-modular.complement` -/
theorem modularUnitary_symplComp (t : ℝ) :
    modularUnitary K.symplComp t = modularUnitary K (-t) := by
  change stripUnitary (1 - realProjLinearPart K.toClosedSubmodule.symplComp) (-t) *
    stripUnitary (realProjLinearPart K.toClosedSubmodule.symplComp) t = _
  rw [realProjLinearPart_symplComp, sub_sub_cancel, modularUnitary, neg_neg,
    (commute_stripUnitary_stripUnitary K (-t) t).eq]

/-- The vectors of `K` whose modular orbit continues to the strip `0 ≤ Im z ≤ 1 / 2`, with values
in the symplectic complement on the upper line, are dense in `K`.
`module: standard-subspace-modular.strip` -/
theorem mem_closure_modular_strip {x : H} (hx : x ∈ K.toClosedSubmodule) :
    x ∈ closure {y | y ∈ K.toClosedSubmodule ∧ ∃ g : ℂ → H,
      DiffContOnCl ℂ g (im ⁻¹' Set.Ioo 0 (1 / 2)) ∧
      (∃ C, ∀ z ∈ im ⁻¹' Set.Icc 0 (1 / 2), ‖g z‖ ≤ C) ∧
      (∀ t : ℝ, g t = modularUnitary K (-t) y) ∧
      ∀ t : ℝ, g (t + I / 2) ∈ K.symplComp.toClosedSubmodule} := by
  sorry

end CftAnyons
