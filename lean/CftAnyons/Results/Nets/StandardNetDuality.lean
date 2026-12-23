/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalMobiusNet
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
import CftAnyons.ForMathlib.StandardSubspaceAdjoint
import CftAnyons.Results.Nets.InvariantStandardSubspace
import CftAnyons.Results.Nets.MobiusGenerators
import CftAnyons.Results.Nets.OneParticleBorchers
import CftAnyons.Results.Nets.PositiveTranslations
import CftAnyons.Results.Nets.StandardSubspaceModular

/-! # Duality for Möbius covariant families of standard subspaces

Let `K` be the standard subspace of the positive half-line, `D` its modular unitaries and `V` the
dilations. By the one-particle theorem of Borchers, applied to the translations on `K` and to their
conjugates by the half turn on the symplectic complement of `K`, the unitary `D t * V (2 π t)`
commutes with the whole representation. So `D` preserves the standard subspace of the complementary
arc, which is then the symplectic complement of `K`. -/

@[expose] public section

open Real

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conjugation by a unitary preserves contractive extensions to the upper half-plane. -/
private theorem HasUpperExtension.conj {T : ℝ → unitary (H →L[ℂ] H)}
    (hT : HasUpperExtension fun a ↦ (T a : H →L[ℂ] H)) (W : unitary (H →L[ℂ] H)) :
    HasUpperExtension fun a ↦ ((W * T a * W⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  obtain ⟨S, hS, hS1, hSd⟩ := hT
  refine ⟨fun z ↦ (W : H →L[ℂ] H) * S z * ((W⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H),
    fun a ↦ by simp only [hS, Submonoid.coe_mul], fun z hz ↦ ?_, fun ξ ↦ ?_⟩
  · rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact hS1 z hz
  · exact (W : H →L[ℂ] H).differentiable.comp_diffContOnCl
      (hSd (((W⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ))

/-- The modular unitaries as elements of the unitary group. -/
private noncomputable def modularGroup (K : StandardSubspace H) (t : ℝ) : unitary (H →L[ℂ] H) :=
  ⟨modularUnitary K t, modularUnitary_mem_unitary K t⟩

private theorem modularGroup_neg (K : StandardSubspace H) (t : ℝ) :
    modularGroup K (-t) = (modularGroup K t)⁻¹ := by
  have hadd (s t : ℝ) : modularGroup K (s + t) = modularGroup K s * modularGroup K t :=
    Subtype.ext (modularUnitary_add K s t)
  have h0 : modularGroup K 0 = 1 := by simpa using hadd 0 0
  rw [eq_inv_iff_mul_eq_one, ← hadd, neg_add_cancel, h0]

/-- The theorem of Borchers in the unitary group. -/
private theorem modularGroup_conj {T : ℝ → unitary (H →L[ℂ] H)}
    (hT : HasUpperExtension fun a ↦ (T a : H →L[ℂ] H)) (hinv : ∀ a, T (-a) = (T a)⁻¹)
    {K : StandardSubspace H} (hK : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K.toClosedSubmodule,
      (T a : H →L[ℂ] H) x ∈ K.toClosedSubmodule) (t a : ℝ) :
    modularGroup K t * T a * (modularGroup K t)⁻¹ = T (exp (-(2 * π * t)) * a) := by
  rw [← modularGroup_neg]
  exact Subtype.ext (hT.modularUnitary_mul_mul (fun a ↦ by rw [hinv]; rfl) hK t a)

section Covariant

variable {U : PSL →* unitary (H →L[ℂ] H)} {K : ProperArc → StandardSubspace H}

/-- The unitary `D t * V (2 π t)` commutes with the representation. -/
private theorem commute_modularGroup_mul_dilate
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    (hmono : ∀ I J : ProperArc, I ≤ J → (K I).toClosedSubmodule ≤ (K J).toClosedSubmodule)
    (hcov : ∀ (g : PSL) (I : ProperArc), ∀ x ∈ (K I).toClosedSubmodule,
      (U g : H →L[ℂ] H) x ∈ (K (g • I)).toClosedSubmodule) (t : ℝ) (g : PSL) :
    modularGroup (K .positiveHalfLine) t * U (mobiusDilate (2 * π * t)) * U g =
      U g * (modularGroup (K .positiveHalfLine) t * U (mobiusDilate (2 * π * t))) := by
  set D := modularGroup (K .positiveHalfLine) t
  have hT := hasUpperExtension_mobiusTranslate hc hU
  have hneg (a : ℝ) : mobiusTranslate (-a) = (mobiusTranslate a)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← mobiusTranslate_add, neg_add_cancel, mobiusTranslate_zero]
  have hVneg (s : ℝ) : mobiusDilate (-s) = (mobiusDilate s)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← mobiusDilate_add, neg_add_cancel, mobiusDilate_zero]
  have hwneg : mobiusRot (-π) = (mobiusRot π)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← mobiusRot_add, neg_add_cancel]
    simpa using mobiusRot_add 0 0
  have hVT (s a : ℝ) : mobiusDilate s * mobiusTranslate a * (mobiusDilate s)⁻¹ =
      mobiusTranslate (exp s * a) := by rw [← hVneg, mobiusDilate_mul_translate_mul_neg]
  -- Translations.
  have h₁ (a : ℝ) : D * U (mobiusTranslate a) * D⁻¹ =
      U (mobiusTranslate (exp (-(2 * π * t)) * a)) :=
    modularGroup_conj (T := fun a ↦ U (mobiusTranslate a)) hT
      (fun a ↦ by rw [hneg, map_inv])
      (fun a ha x hx ↦ hmono _ _ (mobiusTranslate_smul_positiveHalfLine_le ha) (hcov _ _ x hx)) t a
  -- Their conjugates by the half turn, on the symplectic complement.
  let T' (a : ℝ) : PSL := mobiusRot π * mobiusTranslate a * (mobiusRot π)⁻¹
  have hT'neg (a : ℝ) : T' (-a) = (T' a)⁻¹ := by simp only [T', hneg]; group
  have h₂ (a : ℝ) : D * U (T' a) * D⁻¹ = U (T' (exp (2 * π * t) * a)) := by
    have hT' : HasUpperExtension fun a ↦ (U (T' a) : H →L[ℂ] H) := by
      simpa only [T', map_mul, map_inv] using
        HasUpperExtension.conj (T := fun a ↦ U (mobiusTranslate a)) hT (U (mobiusRot π))
    have h := modularGroup_conj (T := fun a ↦ U (T' a)) (K := (K .positiveHalfLine).symplComp) hT'
      (fun a ↦ by rw [hT'neg, map_inv]) (fun a ha x hx ↦ ?_) (-t) a
    · have hD' : modularGroup (K .positiveHalfLine).symplComp (-t) = D := Subtype.ext <| by
        change modularUnitary _ _ = modularUnitary _ _
        rw [modularUnitary_symplComp, neg_neg]
      simpa only [hD', mul_neg, neg_neg] using h
    · have hst : (U (T' a) : H →L[ℂ] H) = star (U (T' (-a)) : H →L[ℂ] H) := by
        rw [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv, ← hT'neg, neg_neg]
      rw [hst]
      refine ClosedSubmodule.star_apply_mem_symplComp (fun y hy ↦ ?_) hx
      have hle := conj_mobiusTranslate_smul_positiveHalfLine_le ha
      rw [hwneg] at hle
      exact hmono _ _ hle (hcov _ _ y hy)
  -- The elements whose unitaries commute with `D t * V (2 π t)` form a subgroup.
  let G : Subgroup PSL :=
    (Subgroup.centralizer {D * U (mobiusDilate (2 * π * t))}).comap U
  have hG (g : PSL) : g ∈ G ↔ D * U (mobiusDilate (2 * π * t)) * U g =
      U g * (D * U (mobiusDilate (2 * π * t))) := by
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
    exact eq_comm
  have key {g h : PSL} (hV : mobiusDilate (2 * π * t) * g * (mobiusDilate (2 * π * t))⁻¹ = h)
      (hDh : D * U h * D⁻¹ = U g) : g ∈ G := by
    rw [hG, ← mul_inv_eq_iff_eq_mul]
    refine Eq.trans ?_ hDh
    rw [← hV]
    simp only [map_mul, map_inv]
    group
  have hexp (a : ℝ) : exp (-(2 * π * t)) * (exp (2 * π * t) * a) = a := by
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hexp' (a : ℝ) : exp (2 * π * t) * (exp (-(2 * π * t)) * a) = a := by
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have htop : G = ⊤ := by
    refine subgroup_eq_top_of_mobiusTranslate_mem (fun a ↦ key (hVT _ a) ?_) fun a ↦ ?_
    · rw [h₁, hexp]
    · rw [hwneg]
      refine key (g := T' a) (h := T' (exp (-(2 * π * t)) * a)) ?_ (by rw [h₂, hexp'])
      have hw := mobiusDilate_mul_mobiusRot_pi (2 * π * t)
      calc _ = (mobiusDilate (2 * π * t) * mobiusRot π) * mobiusTranslate a *
            (mobiusDilate (2 * π * t) * mobiusRot π)⁻¹ := by simp only [T']; group
        _ = mobiusRot π * (mobiusDilate (-(2 * π * t)) * mobiusTranslate a *
            (mobiusDilate (-(2 * π * t)))⁻¹) * (mobiusRot π)⁻¹ := by rw [hw]; group
        _ = _ := by rw [hVT]
  exact (hG g).mp (htop ▸ Subgroup.mem_top g)

/-- The modular unitaries of the positive half-line preserve the subspace of the complement. -/
private theorem modularUnitary_apply_mem_compl
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    (hmono : ∀ I J : ProperArc, I ≤ J → (K I).toClosedSubmodule ≤ (K J).toClosedSubmodule)
    (hcov : ∀ (g : PSL) (I : ProperArc), ∀ x ∈ (K I).toClosedSubmodule,
      (U g : H →L[ℂ] H) x ∈ (K (g • I)).toClosedSubmodule) (t : ℝ) {x : H}
    (hx : x ∈ (K (ProperArc.positiveHalfLine).compl).toClosedSubmodule) :
    modularUnitary (K .positiveHalfLine) t x ∈
      (K (ProperArc.positiveHalfLine).compl).toClosedSubmodule := by
  set V := mobiusDilate (2 * π * t)
  set w := mobiusRot π
  set D := modularGroup (K .positiveHalfLine) t
  have hVK {y : H} (hy : y ∈ (K .positiveHalfLine).toClosedSubmodule) :
      (U V : H →L[ℂ] H) y ∈ (K .positiveHalfLine).toClosedSubmodule := by
    simpa only [V, mobiusDilate_smul_positiveHalfLine] using hcov V _ y hy
  have hw : w • ProperArc.positiveHalfLine = ProperArc.positiveHalfLine.compl :=
    mobiusRot_pi_smul_positiveHalfLine
  have hy : (U w⁻¹ : H →L[ℂ] H) x ∈ (K .positiveHalfLine).toClosedSubmodule := by
    simpa only [← hw, inv_smul_smul] using hcov w⁻¹ _ x hx
  -- `D = w D V V w⁻¹`, because `D V` commutes with the representation and `V w = w V⁻¹`.
  have hD : D = U w * D * U V * U V * U w⁻¹ := by
    have h := commute_modularGroup_mul_dilate hc hU hmono hcov t (w * V)
    have hVw : V * (w * V) = w := by
      rw [← mul_assoc, mobiusDilate_mul_mobiusRot_pi, mul_assoc, ← mobiusDilate_add,
        neg_add_cancel, mobiusDilate_zero, mul_one]
    have h' : D * U w = U w * U V * (D * U V) := by
      rw [← map_mul, ← h, mul_assoc, ← map_mul, hVw]
    have hcV : D * U V * U V = U V * (D * U V) :=
      commute_modularGroup_mul_dilate hc hU hmono hcov t V
    rw [map_inv, eq_mul_inv_iff_mul_eq, h', mul_assoc, ← hcV]
    simp only [mul_assoc]
  have hDx : modularUnitary (K .positiveHalfLine) t x = (U w : H →L[ℂ] H)
      (modularUnitary (K .positiveHalfLine) t
        ((U V : H →L[ℂ] H) ((U V : H →L[ℂ] H) ((U w⁻¹ : H →L[ℂ] H) x)))) :=
    congrArg (fun A : unitary (H →L[ℂ] H) ↦ (A : H →L[ℂ] H) x) hD
  rw [hDx, ← hw]
  exact hcov w _ _ (modularUnitary_apply_mem _ t (hVK (hVK hy)))

end Covariant

/-- **One-particle Haag duality.** Let `K` be an isotone and local family of standard subspaces on
the proper arcs, covariant under a strongly continuous representation of the Möbius group with
positive rotation energy. Then the subspace of the complementary arc is the symplectic complement.
`module: standard-net-duality.main` -/
theorem standardSubspace_compl_eq_symplComp {U : PSL →* unitary (H →L[ℂ] H)}
    (hc : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ) (hU : HasPositiveRotationEnergy U)
    {K : ProperArc → StandardSubspace H}
    (hmono : ∀ I J : ProperArc, I ≤ J → (K I).toClosedSubmodule ≤ (K J).toClosedSubmodule)
    (hcov : ∀ (g : PSL) (I : ProperArc), ∀ x ∈ (K I).toClosedSubmodule,
      (U g : H →L[ℂ] H) x ∈ (K (g • I)).toClosedSubmodule)
    (hloc : ∀ I : ProperArc, (K I.compl).toClosedSubmodule ≤ (K I).symplComp.toClosedSubmodule)
    (I : ProperArc) : K I.compl = (K I).symplComp := by
  have h₀ : K (ProperArc.positiveHalfLine).compl = (K .positiveHalfLine).symplComp :=
    eq_of_modularUnitary_invariant (hloc _) fun t x hx ↦ by
      rw [modularUnitary_symplComp]
      exact modularUnitary_apply_mem_compl hc hU hmono hcov (-t) hx
  obtain ⟨g, rfl⟩ := exists_mobius_smul_positiveHalfLine I
  refine StandardSubspace.toClosedSubmodule_inj.mp (le_antisymm (hloc _) fun x hx ↦ ?_)
  have hy : (U g⁻¹ : H →L[ℂ] H) x ∈ (K (ProperArc.positiveHalfLine).compl).toClosedSubmodule := by
    rw [h₀, map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]
    exact ClosedSubmodule.star_apply_mem_symplComp (hcov g _) hx
  have hx' := hcov g _ _ hy
  rw [mobius_smul_compl] at hx'
  have hgx : (U g : H →L[ℂ] H) ((U g⁻¹ : H →L[ℂ] H) x) = x := by
    change ((U g * U g⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x = x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rwa [hgx] at hx'

end CftAnyons
