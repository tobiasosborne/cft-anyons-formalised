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
    trace_comp_comm (X' := B') (Y' := A') k† (g ≫ x†), Category.assoc]

/-- A multiple of an isometry whose factor is a matrix element of its own adjoint. -/
private theorem norm_apply_le_of_adjoint_comp_self {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (J : E →L[ℂ] F) (v : E) (g : F)
    (h : J.adjoint ∘L J = ⟪v, J.adjoint g⟫_ℂ • 1) (u : E) : ‖J u‖ ≤ ‖u‖ * ‖v‖ * ‖g‖ := by
  set c := ⟪v, J.adjoint g⟫_ℂ
  have hJ : ‖J‖ ≤ √‖c‖ := J.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _), J.apply_norm_sq_eq_inner_adjoint_right, h]
    change (⟪x, c • x⟫_ℂ).re ≤ _
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    simp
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
  exact ⟨E.symm, fun l α ↦ (hs (α ≫ E.symm l)).symm.trans
    (congrArg (· • 𝟙 p.obj) (LinearMap.congr_fun (E.apply_symm_apply l) α))⟩

/-- Composition with a morphism of the centre, as an operator between the ring spaces. -/
private noncomputable def precomp {p q : Puncture C} (k : q.obj ⟶ p.obj) :
    RingSpace p.obj.obj p.dual Y n →L[ℂ] RingSpace q.obj.obj q.dual Y n :=
  LinearMap.toContinuousLinearMap (E := RingSpace p.obj.obj p.dual Y n)
    (F' := RingSpace q.obj.obj q.dual Y n) (Linear.leftComp ℂ (tensorPow Y n) k.hom.f)

private theorem adjoint_precomp {p q : Puncture C} (k : q.obj ⟶ p.obj) :
    (precomp k : RingSpace p.obj.obj p.dual Y n →L[ℂ] _).adjoint = precomp k† :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g x ↦ by
    rw [← inner_conj_symm, ← inner_conj_symm g]
    exact congrArg _ (traceForm_comp_left k.hom.f x g).symm).symm

private theorem precomp_comp {p q r : Puncture C} (k : q.obj ⟶ p.obj) (l : r.obj ⟶ q.obj)
    (x : RingSpace p.obj.obj p.dual Y n) : precomp (l ≫ k) x = precomp l (precomp k x) :=
  Category.assoc l.hom.f k.hom.f x

private theorem precomp_smul_id (c : ℂ) (x : RingSpace p.obj.obj p.dual Y n) :
    precomp (c • 𝟙 p.obj) x = c • x :=
  (Linear.smul_comp _ _ _ c (𝟙 p.obj.obj.1) x).trans (congrArg (c • ·) (Category.id_comp _))

variable (hp : ∀ h : p.obj.obj ⟶ p.obj.obj, ∃ c : ℂ, h.f = c • 𝟙 p.obj.obj.1)
  (hp0 : 𝟙 p.obj.obj.1 ≠ 0)

include hp hp0

/-- The morphism `k : q ⟶ p` with `α ≫ k = ⟪v, α ≫ g⟫` for all `α : p ⟶ q`. -/
private theorem exists_transition (v : RingSpace p.obj.obj p.dual Y n) (q : Puncture C) :
    ∃ K : RingSpace q.obj.obj q.dual Y n →ₗ[ℂ] (q.obj ⟶ p.obj),
      ∀ g α, α ≫ K g = ⟪v, precomp α g⟫_ℂ • 𝟙 p.obj := by
  obtain ⟨E, hE⟩ := exists_dual_equiv hp hp0 q
  let φ : RingSpace q.obj.obj q.dual Y n →ₗ[ℂ] (p.obj ⟶ q.obj) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun g α ↦ ⟪v, precomp α g⟫_ℂ)
      (fun g g' α ↦ by rw [map_add, inner_add_right])
      (fun c g α ↦ by rw [map_smul, inner_smul_right]; rfl)
      (fun g α β ↦ (congrArg (⟪v, ·⟫_ℂ) (Preadditive.add_comp _ _ _ α.hom.f β.hom.f g)).trans
        (inner_add_right _ _ _))
      (fun c g α ↦ (congrArg (⟪v, ·⟫_ℂ) (Linear.smul_comp _ _ _ c α.hom.f g)).trans
        (inner_smul_right _ _ _))
  exact ⟨E ∘ₗ φ, fun g α ↦ hE (φ g) α⟩

/-- Every rank one operator on the ring space at a simple puncture is the block of a natural
family. -/
private theorem exists_family_rankOne (u v : RingSpace p.obj.obj p.dual Y n) :
    ∃ T : naturalFamilyAlgebra C Y n, ∀ g, punctureProjection p Y n T g = ⟪v, g⟫_ℂ • u := by
  choose K hK using fun v : RingSpace p.obj.obj p.dual Y n ↦ exists_transition hp hp0 v
  -- the diagonal blocks and their naturality
  let B (u v) (q : Puncture C) :
      RingSpace q.obj.obj q.dual Y n →L[ℂ] RingSpace q.obj.obj q.dual Y n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun g ↦ precomp (K v q g) u
        map_add' := fun g g' ↦ by
          rw [map_add]
          exact Preadditive.add_comp _ _ _ (K v q g).hom.f (K v q g').hom.f u
        map_smul' := fun c g ↦ by
          rw [map_smul]
          exact Linear.smul_comp _ _ _ c (K v q g).hom.f u }
  have hB (u v q g) : B u v q g = precomp (K v q g) u := rfl
  have hn (u v) (q r : Puncture C) (φ : q.obj ⟶ r.obj) (g : RingSpace r.obj.obj r.dual Y n) :
      B u v q (precomp φ g) = precomp φ (B u v r g) := by
    rw [hB, hB, ← precomp_comp]
    refine congrArg (fun k ↦ precomp k u) (centre_hom_ext fun α ↦ ?_)
    rw [hK, ← precomp_comp, ← Category.assoc, hK]
  have hb (u v q) : ‖B u v q‖ ≤ ‖u‖ * ‖v‖ := by
    refine (B u v q).opNorm_le_bound (by positivity) fun g ↦ ?_
    refine norm_apply_le_of_adjoint_comp_self (precomp (K v q g)) v g ?_ u
    ext1 x
    rw [adjoint_precomp]
    change precomp _ (precomp _ x) = _
    rw [← precomp_comp, hK, precomp_smul_id]
    rfl
  -- the adjoint family exchanges the two vectors
  have ha (u v q) : (B u v q).adjoint = B v u q := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g' g ↦ ?_).symm
    have h₁ : ⟪precomp (K u q g') v, g⟫_ℂ • 𝟙 p.obj = (K u q g')† ≫ K v q g := by
      rw [hK, ← adjoint_precomp, ContinuousLinearMap.adjoint_inner_right]
    have h₂ : ⟪precomp (K v q g) u, g'⟫_ℂ • 𝟙 p.obj = (K v q g)† ≫ K u q g' := by
      rw [hK, ← adjoint_precomp, ContinuousLinearMap.adjoint_inner_right]
    have h₃ := congrArg DaggerCategory.dagger h₂
    rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger, ← h₁, DaggerLinear.dagger_smul,
      DaggerCategory.dagger_id] at h₃
    rw [hB, hB, ← inner_conj_symm g']
    refine smul_left_injective ℂ (fun h ↦ hp0 (congrArg (fun k ↦ k.hom.f) h)) h₃.symm
  have hnat (u v) : IsNaturalFamily (lp.diagonal (B u v) (by positivity) (hb u v)) :=
    ⟨fun _ _ h ↦ lp.operatorBlock_diagonal_ne _ _ _ h, fun q r φ g ↦ by
      have h (q : Puncture C) : block (lp.diagonal (B u v) (by positivity) (hb u v)) q q =
          B u v q := lp.operatorBlock_diagonal_same _ _ _ q
      rw [h, h]
      exact hn u v q r φ g⟩
  refine ⟨⟨lp.diagonal (B u v) (by positivity) (hb u v), hnat u v, ?_⟩, fun g ↦ ?_⟩
  · have h : (lp.diagonal (B u v) (by positivity) (hb u v)).adjoint =
        lp.diagonal (B v u) (by positivity) (hb v u) := by
      rw [lp.adjoint_diagonal]
      ext x q
      simp only [lp.diagonal_apply, ha]
    rw [ContinuousLinearMap.star_eq_adjoint, h]
    exact hnat v u
  · refine (DFunLike.congr_fun (lp.operatorBlock_diagonal_same (B u v) (by positivity)
      (hb u v) p) g).trans ?_
    rw [hB, ← Category.id_comp (K v p g), hK, precomp_smul_id]
    exact congrArg (fun x ↦ ⟪v, x⟫_ℂ • u) (Category.id_comp _)

end Simple

/-- At a simple puncture every bounded operator on the ring space is the block of a natural family.
`module: puncture-projection.surjective` -/
theorem punctureProjection_surjective {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (p : Puncture C)
    (hp : ∀ h : p.obj.obj ⟶ p.obj.obj, ∃ c : ℂ, h.f = c • 𝟙 p.obj.obj.1) (hp0 : 𝟙 p.obj.obj.1 ≠ 0)
    (Y : C) (n : ℕ) : Function.Surjective (punctureProjection p Y n) := by
  intro A
  let b := stdOrthonormalBasis ℂ (RingSpace p.obj.obj p.dual Y n)
  choose T hT using fun i ↦ exists_family_rankOne hp hp0 (A (b i)) (b i)
  refine ⟨∑ i, T i, ContinuousLinearMap.ext fun g ↦ ?_⟩
  rw [map_sum, sum_apply]
  simp only [hT, ← map_smul, ← map_sum]
  exact congrArg A (b.sum_repr' g)

/-- At a simple puncture the stage projection is onto the bounded operators on the ring space.
`module: puncture-projection.stage_surjective` -/
theorem stagePunctureProjection_surjective {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (p : Puncture C)
    (hp : ∀ h : p.obj.obj ⟶ p.obj.obj, ∃ c : ℂ, h.f = c • 𝟙 p.obj.obj.1) (hp0 : 𝟙 p.obj.obj.1 ≠ 0)
    (Y : C) (M : ℕ) : Function.Surjective (stagePunctureProjection p Y M) := by
  intro A
  obtain ⟨T, hT⟩ := punctureProjection_surjective p hp hp0 Y M A
  refine ⟨(stageEquiv Y M).symm T, ?_⟩
  rw [stagePunctureProjection_apply]
  exact (congrArg (punctureProjection p Y M) ((stageEquiv Y M).apply_symm_apply T)).trans hT

end CategoryTheory.Center
