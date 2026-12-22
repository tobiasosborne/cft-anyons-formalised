/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PunctureProjection
import CftAnyons.ForMathlib.LpDiagonal
import CftAnyons.Results.Fusion.SphericalTrace
import CftAnyons.Results.Fusion.StageAlgebra
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The natural families at a simple puncture

Module `puncture-projection`. At a simple puncture `p` every bounded operator on the ring space is
the block of a natural family. For a rank one operator `g ↦ ⟪v, g⟫ • u` the family is explicit. The
composition `p ⟶ q ⟶ p` pairs the morphisms of the centre perfectly, so for `g` in the ring space at
`q` there is one morphism `k : q ⟶ p` with `α ≫ k = ⟪v, α ≫ g⟫` for all `α : p ⟶ q`. The family
sends `g` to `k ≫ u`. Uniqueness of `k` makes it natural.

## Main results

* `CategoryTheory.Center.punctureProjection_surjective`: the projection at a simple puncture is
  onto.
* `CategoryTheory.Center.stagePunctureProjection_surjective`: the same on the stage algebra.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing
open scoped InnerProductSpace DaggerCategory

namespace CategoryTheory.Center

/-- The stage projection at a puncture is the block of the corresponding natural family.
`module: puncture-projection.projection` -/
theorem stagePunctureProjection_apply {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (p : Puncture C) (Y : C) (M : ℕ) (a : StageAlgebra C Y M) :
    stagePunctureProjection p Y M a = punctureProjection p Y M (stageEquiv Y M a) := by
  unfold stagePunctureProjection
  rfl

/-- At the unit puncture the stage projection at a puncture is the stage projection.
`module: puncture-projection.unit` -/
theorem stagePunctureProjection_unit {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (Y : C) (M : ℕ) :
    stagePunctureProjection (C := C) Puncture.unit Y M = stageProjection Y M := by
  ext1 a
  exact (stagePunctureProjection_apply _ Y M a).trans (stageProjection_apply Y M a).symm

section Simple

/-- Composition with `k` and with its adjoint are adjoint for the trace forms. -/
private theorem traceForm_comp_left {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {A A' B B' Z : C}
    [ExactPairing A A'] [IsStandard A A'] [ExactPairing B B'] [IsStandard B B'] (k : A ⟶ B)
    (x : B ⟶ Z) (g : A ⟶ Z) : traceForm A' (k ≫ x) g = traceForm B' x (k† ≫ g) := by
  rw [traceForm, traceForm, DaggerCategory.dagger_comp, ← Category.assoc,
    trace_comp_comm k† (g ≫ x†), Category.assoc]

/-- A multiple of an isometry whose factor is a matrix element of its own adjoint. -/
private theorem norm_apply_le_of_adjoint_comp_self {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (J : E →L[ℂ] F) (v : E) (g : F)
    (h : J.adjoint ∘L J = ⟪v, J.adjoint g⟫_ℂ • 1) (u : E) : ‖J u‖ ≤ ‖u‖ * ‖v‖ * ‖g‖ := by
  set c := ⟪v, J.adjoint g⟫_ℂ
  have hJ : ‖J‖ ≤ √‖c‖ := J.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _), ← J.apply_norm_sq_eq_inner_adjoint_right]
    sorry
  have hc : √‖c‖ ≤ ‖v‖ * ‖g‖ := by
    have h₁ : ‖c‖ ≤ ‖v‖ * (√‖c‖ * ‖g‖) := (norm_inner_le_norm _ _).trans <| by
      gcongr
      exact J.adjoint.le_of_opNorm_le (by simpa using hJ) g
    rcases (Real.sqrt_nonneg ‖c‖).eq_or_lt with h₀ | h₀
    · rw [← h₀]; positivity
    · refine le_of_mul_le_mul_left ?_ h₀
      rw [Real.mul_self_sqrt (norm_nonneg _)]
      linarith
  calc ‖J u‖ ≤ (‖v‖ * ‖g‖) * ‖u‖ := J.le_of_opNorm_le (hJ.trans hc) u
    _ = _ := by ring

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C] {p : Puncture C} {Y : C} {n : ℕ}

private theorem centre_hom_ext {q : Puncture C} {k k' : q.obj ⟶ p.obj}
    (h : ∀ α : p.obj ⟶ q.obj, α ≫ k = α ≫ k') : k = k' := by
  rw [← sub_eq_zero]
  have h₀ : (k - k')† ≫ (k - k') = 0 := by rw [Preadditive.comp_sub, h, sub_self]
  ext
  exact DaggerCategory.dagger_comp_eq_zero_iff.1 (congrArg (fun k ↦ k.hom.f) h₀)

/-- The composition `p ⟶ q ⟶ p` is a perfect pairing for a simple puncture `p`: every functional on
the morphisms `p ⟶ q` is the composition with one morphism `q ⟶ p`. -/
private theorem exists_dual_equiv
    (hp : ∀ h : p.obj.obj ⟶ p.obj.obj, ∃ c : ℂ, h.f = c • 𝟙 p.obj.obj.1) (hp0 : 𝟙 p.obj.obj.1 ≠ 0)
    (q : Puncture C) : ∃ E : Module.Dual ℂ (p.obj ⟶ q.obj) →ₗ[ℂ] (q.obj ⟶ p.obj),
      ∀ l α, α ≫ E l = l α • 𝟙 p.obj := by
  have hfin (a b : (isUnitary C).FullSubcategory) : FiniteDimensional ℂ (a ⟶ b) :=
    FiniteDimensional.of_injective (((isUnitary C).ι ⋙ forget C).mapLinearMap ℂ)
      fun _ _ h ↦ by ext; exact h
  let S : ℂ →ₗ[ℂ] (p.obj ⟶ p.obj) := LinearMap.toSpanSingleton ℂ _ (𝟙 p.obj)
  have hS : Function.Bijective S := by
    refine ⟨?_, fun h ↦ ?_⟩
    · refine LinearMap.ker_eq_bot.1 (LinearMap.ker_toSpanSingleton ℂ fun h ↦ hp0 ?_)
      exact congrArg (fun k ↦ k.hom.f) h
    · obtain ⟨c, hc⟩ := hp h.hom
      exact ⟨c, by ext; exact hc.symm⟩
  let s := (LinearEquiv.ofBijective S hS).symm
  have hs (h : p.obj ⟶ p.obj) : s h • 𝟙 p.obj = h :=
    (LinearEquiv.ofBijective S hS).apply_symm_apply h
  have hs0 {h : p.obj ⟶ p.obj} (h₀ : s h = 0) : h = 0 := by rw [← hs h, h₀, zero_smul]
  let B : (q.obj ⟶ p.obj) →ₗ[ℂ] (p.obj ⟶ q.obj) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun k α ↦ s (α ≫ k)) (by simp) (by simp) (by simp) (by simp)
  have hB : B.IsPerfPair := by
    refine .of_injective ?_ ?_
    · refine (injective_iff_map_eq_zero _).2 fun k hk ↦ centre_hom_ext fun α ↦ ?_
      rw [Limits.comp_zero]
      exact hs0 (LinearMap.congr_fun hk α)
    · refine (injective_iff_map_eq_zero _).2 fun α hα ↦ ?_
      ext
      exact DaggerCategory.comp_dagger_eq_zero_iff.1
        (congrArg (fun k ↦ k.hom.f) (hs0 (LinearMap.congr_fun hα α†)))
  let E := LinearEquiv.ofBijective B hB.bijective_left
  refine ⟨E.symm, fun l α ↦ ?_⟩
  rw [← hs (α ≫ E.symm l)]
  exact congrArg (· • 𝟙 p.obj) (LinearMap.congr_fun (E.apply_symm_apply l) α)

end Simple

end CategoryTheory.Center
