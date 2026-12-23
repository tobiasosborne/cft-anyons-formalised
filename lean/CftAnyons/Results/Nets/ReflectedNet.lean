/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.TensorNet

/-! # The reflected net is completely rational if the net is

The reflection of the circle fixes the point at infinity and conjugates the rotation by `x` turns to
the rotation by `-x` turns and orientation-preserving diffeomorphisms to such diffeomorphisms.
-/

@[expose] public section

open Set OnePoint

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Points and arcs -/

private theorem circleReflection_turn (t : ℝ) :
    circleReflection (circleTurnPoint t) = circleTurnPoint (-t) := by
  rw [circleTurnPoint, circleReflection_symm_exp, circleTurnPoint, mul_neg]

private theorem circleReflection_rot (θ : ℝ) (p : OnePoint ℝ) :
    circleReflection (mobiusRot θ • p) = mobiusRot (-θ) • circleReflection p := by
  apply netCayley.injective
  rw [netCayley_circleReflection, netCayley_rot_smul, netCayley_rot_smul,
    netCayley_circleReflection, mul_inv, Circle.exp_neg]

private theorem isBounded_reflect {I : ProperArc} (h : I.IsBounded) :
    (I.map circleReflection).IsBounded := by
  rw [ProperArc.IsBounded, ProperArc.coe_map, ← Homeomorph.image_closure]
  rintro ⟨p, hp, he⟩
  have : p = OnePoint.infty := by
    rw [← circleReflection_circleReflection p, he, circleReflection_infty]
  exact h (this ▸ hp)

private theorem disjoint_reflect_iff {I J : ProperArc} :
    Disjoint ((I.map circleReflection : ProperArc) : Set (OnePoint ℝ)) (J.map circleReflection) ↔
      Disjoint (I : Set (OnePoint ℝ)) J :=
  disjoint_image_iff circleReflection.injective

/-! ### Conjugation of diffeomorphisms -/

/-- If `f` is a lift of `g`, then `t ↦ -f (-t)` is a lift of the conjugate by the reflection. -/
private theorem conj_mem_circleDiffeoGroup {g : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hg : g ∈ circleDiffeoGroup) :
    (circleReflection.trans g).trans circleReflection ∈ circleDiffeoGroup := by
  obtain ⟨f, hf, hs, hsi, hp, hl⟩ := hg
  refine mem_circleDiffeoGroup_of_lift (((Homeomorph.neg ℝ).trans f).trans (Homeomorph.neg ℝ))
    (fun a b h ↦ ?_) (hs.comp contDiff_neg).neg (hsi.comp contDiff_neg).neg (fun t ↦ ?_) fun t ↦ ?_
  · exact neg_lt_neg (hf (neg_lt_neg h))
  · change -f (-(t + 1)) = -f (-t) + 1
    have := hp (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at this
    linarith
  · change circleReflection (g (circleReflection (circleTurnPoint t))) = circleTurnPoint (-f (-t))
    rw [circleReflection_turn, hl, circleReflection_turn]

/-- The conjugate of a diffeomorphism by the reflection. -/
private def reflConj (g : circleDiffeoGroup) : circleDiffeoGroup :=
  ⟨(circleReflection.trans g.val).trans circleReflection, conj_mem_circleDiffeoGroup g.2⟩

private theorem reflConj_apply (g : circleDiffeoGroup) (p : OnePoint ℝ) :
    (reflConj g).val p = circleReflection (g.val (circleReflection p)) := rfl

private theorem reflConj_mul (g h : circleDiffeoGroup) :
    reflConj (g * h) = reflConj g * reflConj h := by
  refine Subtype.ext (Homeomorph.ext fun p ↦ ?_)
  change circleReflection (g.val (h.val (circleReflection p))) =
    circleReflection (g.val (circleReflection (circleReflection (h.val (circleReflection p)))))
  rw [circleReflection_circleReflection]

private theorem map_reflConj (g : circleDiffeoGroup) (I : ProperArc) :
    (I.map circleReflection).map (reflConj g).val = (I.map g.val).map circleReflection := by
  apply ProperArc.ext
  simp only [ProperArc.coe_map, image_image, reflConj_apply, circleReflection_circleReflection]

private theorem closure_moved_reflConj (g : circleDiffeoGroup) :
    closure {p | (reflConj g).val p ≠ p} = circleReflection '' closure {p | g.val p ≠ p} := by
  rw [Homeomorph.image_closure]
  congr 1
  ext p
  constructor
  · refine fun h ↦ ⟨circleReflection p, fun he ↦ h ?_, circleReflection_circleReflection p⟩
    rw [reflConj_apply, he, circleReflection_circleReflection]
  · rintro ⟨q, hq, rfl⟩ he
    rw [reflConj_apply, circleReflection_circleReflection] at he
    exact hq (circleReflection.injective he)

private theorem localImplementers_reflect {A : CircleNet H}
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (h : LocalImplementers A circleDiffeoGroup U) :
    LocalImplementers A.reflect circleDiffeoGroup fun g ↦ U (reflConj g) where
  covariant g I := by
    simpa only [CircleNet.reflect_algebras, map_reflConj] using
      h.covariant (reflConj g) (I.map circleReflection)
  local_mem g I hI := h.local_mem (reflConj g) (I.map circleReflection) <| by
    rw [closure_moved_reflConj, ProperArc.coe_map]
    exact image_mono hI
  projective_mul g k := by
    simpa only [reflConj_mul] using h.projective_mul (reflConj g) (reflConj k)

private theorem isProjectivelyContinuous_reflect {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (h : IsProjectivelyContinuous U) : IsProjectivelyContinuous fun g ↦ U (reflConj g) := by
  intro n S F k hF hk
  refine h n S (fun s t ↦ -F s (-t)) (fun s ↦ reflConj (k s)) (fun s hs t ↦ ?_) fun s t ↦ ?_
  · exact ((hF s hs (-t)).comp (s, t) (contDiffAt_fst.prodMk contDiffAt_snd.neg)).neg
  · rw [reflConj_apply, circleReflection_turn, hk, circleReflection_turn]

/-! ### The clauses for the reflected net -/

private theorem isRotationCovariant_reflect {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (h : A.IsRotationCovariant R) : A.reflect.IsRotationCovariant fun x ↦ R (-x) where
  map_zero := by simpa using h.map_zero
  map_add x y := by rw [neg_add, h.map_add]
  map_one := by
    have := h.map_add (-1) 1
    rw [neg_add_cancel, h.map_zero, h.map_one, mul_one] at this
    exact this.symm
  continuous ξ := (h.continuous ξ).comp continuous_neg
  vacuum x := h.vacuum _
  covariant x I := by
    refine (h.covariant (-x) (I.map circleReflection)).trans ?_
    change (A.algebras _ : Set (H →L[ℂ] H)) = A.algebras _
    congr 2
    apply ProperArc.ext
    simp only [coe_mobius_smul_arc, ProperArc.coe_map, image_image]
    refine image_congr fun p _ ↦ ?_
    rw [circleReflection_rot]
    congr 2
    ring

private theorem isHaagDual_reflect {A : CircleNet H} (h : A.IsHaagDual) :
    A.reflect.IsHaagDual := fun I ↦ by
  change A.algebras (I.compl.map circleReflection) = (A.algebras (I.map circleReflection)).commutant
  rw [← h]
  congr 1
  apply ProperArc.ext
  rw [ProperArc.coe_map, ProperArc.coe_compl, ProperArc.coe_compl, ProperArc.coe_map,
    Homeomorph.image_interior, Homeomorph.image_compl]

private theorem isStronglyAdditive_reflect {A : CircleNet H} (h : A.IsStronglyAdditive) :
    A.reflect.IsStronglyAdditive := fun I I₁ I₂ p hp hI ↦
  h (I.map circleReflection) (I₁.map circleReflection) (I₂.map circleReflection)
    (circleReflection p) (mem_image_of_mem _ hp) <| by
      simp only [ProperArc.coe_map]
      rw [← image_union, ← hI, image_sdiff circleReflection.injective, image_singleton]

private theorem hasSplitProperty_reflect {A : CircleNet H} (h : A.HasSplitProperty) :
    A.reflect.HasSplitProperty := fun J I hJ ↦
  h (J.map circleReflection) (I.map circleReflection) <| by
    rw [ProperArc.CompactlyInside, ProperArc.coe_map, ProperArc.coe_map, ← Homeomorph.image_closure]
    exact image_mono hJ

private theorem twoArcDual_reflect (A : CircleNet H) (I₁ I₂ : ProperArc) :
    A.reflect.twoArcDual I₁ I₂ =
      A.twoArcDual (I₁.map circleReflection) (I₂.map circleReflection) := by
  ext x
  rw [CircleNet.mem_twoArcDual_iff, CircleNet.mem_twoArcDual_iff]
  refine ⟨fun h J hJ h₁ h₂ a ha ↦ ?_, fun h J hJ h₁ h₂ a ha ↦
    h _ (isBounded_reflect hJ) (disjoint_reflect_iff.mpr h₁) (disjoint_reflect_iff.mpr h₂) a ha⟩
  refine h (J.map circleReflection) (isBounded_reflect hJ) ?_ ?_ a (by simpa using ha)
  · rw [← disjoint_reflect_iff]; simpa using h₁
  · rw [← disjoint_reflect_iff]; simpa using h₂

private theorem hasFiniteTwoIntervalIndex_reflect {A : CircleNet H}
    (h : A.HasFiniteTwoIntervalIndex) : A.reflect.HasFiniteTwoIntervalIndex :=
  fun I₁ I₂ h₁ h₂ hd ↦ by
  rw [twoArcDual_reflect]
  refine h _ _ (isBounded_reflect h₁) (isBounded_reflect h₂) ?_
  rw [ProperArc.coe_map, ProperArc.coe_map, ← Homeomorph.image_closure, ← Homeomorph.image_closure]
  exact (disjoint_image_iff circleReflection.injective).mpr hd

/-- If a net with rotations `Rot` and heat `X` satisfies the interval, covariance and heat
hypotheses of L94, then so does the reflected net with the rotations `x ↦ Rot (-x)` and the same
heat. `module: reflected-net.main` -/
theorem IsCompletelyRationalVacuumNet.reflect {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (h : IsCompletelyRationalVacuumNet A Rot X) :
    IsCompletelyRationalVacuumNet A.reflect (fun x ↦ Rot (-x)) X where
  dynamics := { h.dynamics with rotation_comp := fun x ↦ h.dynamics.rotation_comp (-x) }
  rotation := isRotationCovariant_reflect h.rotation
  haag := isHaagDual_reflect h.haag
  additive := isStronglyAdditive_reflect h.additive
  implementers := by
    obtain ⟨U, hU, hc⟩ := h.implementers
    exact ⟨_, localImplementers_reflect hU, isProjectivelyContinuous_reflect hc⟩
  split := hasSplitProperty_reflect h.split
  index := hasFiniteTwoIntervalIndex_reflect h.index

end CftAnyons
