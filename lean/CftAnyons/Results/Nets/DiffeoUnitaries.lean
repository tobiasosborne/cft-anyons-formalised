/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleDiffeo
public import CftAnyons.Defs.UltralocalNet
import CftAnyons.Defs.CircleDiffeoLift
import CftAnyons.ForMathlib.ContDiffAtPartialDeriv
import CftAnyons.ForMathlib.IsometryStrongContinuity
import CftAnyons.ForMathlib.LpWeightedCompContinuity

/-!
# The diffeomorphisms of the circle act on the square integrable functions of the turn

A diffeomorphism `g` of the circle acts on `L²(ℝ/ℤ)` by `(u(g) f)(g t) √(g'(t)) = f(t)`. This is a
unitary representation. It moves the projections of the arcs as `g` moves the arcs, it is trivial
off an arc that contains the support of `g`, and it is strongly continuous along smooth families.

In the proof `turnMap g` is the homeomorphism of `ℝ/ℤ` that `g` induces, and `turnDeriv g` is its
derivative.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UnitAddCircle
open scoped ContDiff

namespace CftAnyons

/-! ### The induced homeomorphism of the turn and its derivative -/

/-- The turns are homeomorphic to the points of the circle. -/
private noncomputable def turnHomeo : AddCircle (1 : ℝ) ≃ₜ OnePoint ℝ :=
  isHomeomorph_lift_circleTurnPoint.homeomorph _

private theorem turnHomeo_coe (t : ℝ) : turnHomeo t = circleTurnPoint t := rfl

/-- The homeomorphism of the turn that a diffeomorphism of the circle induces. -/
private noncomputable def turnMap (g : circleDiffeoGroup) :
    AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) :=
  turnHomeo.trans (g.val.trans turnHomeo.symm)

private theorem turnHomeo_turnMap (g : circleDiffeoGroup) (x : AddCircle (1 : ℝ)) :
    turnHomeo (turnMap g x) = g.val (turnHomeo x) :=
  turnHomeo.apply_symm_apply _

private theorem turnMap_one (x : AddCircle (1 : ℝ)) : turnMap 1 x = x :=
  turnHomeo.symm_apply_apply x

private theorem turnMap_mul (g h : circleDiffeoGroup) (x : AddCircle (1 : ℝ)) :
    turnMap (g * h) x = turnMap g (turnMap h x) := by
  apply turnHomeo.injective
  simp only [turnHomeo_turnMap]
  rfl

private theorem turnMap_coe {g : circleDiffeoGroup} {t s : ℝ}
    (h : g.val (circleTurnPoint t) = circleTurnPoint s) : turnMap g t = s := by
  apply turnHomeo.injective
  rw [turnHomeo_turnMap, turnHomeo_coe, h, turnHomeo_coe]

/-- A lift of a diffeomorphism in turns. -/
private noncomputable def turnLift (g : circleDiffeoGroup) : DiffeoLift :=
  (exists_diffeoLift g).choose

private theorem apply_circleTurnPoint (g : circleDiffeoGroup) (t : ℝ) :
    g.val (circleTurnPoint t) = circleTurnPoint ((turnLift g).val t) :=
  (exists_diffeoLift g).choose_spec t

/-- The derivative of a diffeomorphism of the circle in turns. -/
private noncomputable def turnDeriv (g : circleDiffeoGroup) : AddCircle (1 : ℝ) → ℝ :=
  (turnLift g).periodic_deriv.lift

private theorem turnDeriv_pos (g : circleDiffeoGroup) (x : AddCircle (1 : ℝ)) :
    0 < turnDeriv g x := by
  induction x using QuotientAddGroup.induction_on with | _ t
  exact (turnLift g).deriv_pos t

private theorem continuous_turnDeriv (g : circleDiffeoGroup) : Continuous (turnDeriv g) :=
  ((turnLift g).contDiff.continuous_deriv (by simp)).quotient_lift _

/-- The derivative in turns is that of any map of the line which describes `g` near the point. -/
private theorem turnDeriv_coe {g : circleDiffeoGroup} {φ : ℝ → ℝ} {t : ℝ} (hφ : ContinuousAt φ t)
    (h : ∀ᶠ s in 𝓝 t, g.val (circleTurnPoint s) = circleTurnPoint (φ s)) :
    turnDeriv g t = deriv φ t := by
  refine deriv_eq_of_circleTurnPoint_comp_eq (turnLift g).val.continuous.continuousAt hφ ?_
  filter_upwards [h] with s hs
  rw [← apply_circleTurnPoint, hs]

private theorem turnDeriv_one (x : AddCircle (1 : ℝ)) : turnDeriv 1 x = 1 := by
  induction x using QuotientAddGroup.induction_on with | _ t
  exact (turnDeriv_coe continuousAt_id (Eventually.of_forall fun _ ↦ rfl)).trans (deriv_id t)

private theorem turnDeriv_mul (g h : circleDiffeoGroup) (x : AddCircle (1 : ℝ)) :
    turnDeriv (g * h) x = turnDeriv g (turnMap h x) * turnDeriv h x := by
  induction x using QuotientAddGroup.induction_on with | _ t
  rw [turnMap_coe (apply_circleTurnPoint h t)]
  refine (turnDeriv_coe (turnLift g * turnLift h).val.continuous.continuousAt
    (.of_forall fun s ↦ ?_)).trans (DiffeoLift.deriv_mul _ _ t)
  change g.val (h.val _) = _
  rw [apply_circleTurnPoint, apply_circleTurnPoint, DiffeoLift.mul_apply]

/-! ### The unitaries -/

/-- The square root of the derivative, as a complex weight. -/
private noncomputable def turnWeight (g : circleDiffeoGroup) (x : AddCircle (1 : ℝ)) : ℂ :=
  (√(turnDeriv g x) : ℝ)

private theorem continuous_turnWeight (g : circleDiffeoGroup) : Continuous (turnWeight g) :=
  Complex.continuous_ofReal.comp (continuous_turnDeriv g).sqrt

private theorem turnWeight_mul (g h : circleDiffeoGroup) (x : AddCircle (1 : ℝ)) :
    turnWeight (g * h) x = turnWeight h x * turnWeight g (turnMap h x) := by
  rw [turnWeight, turnDeriv_mul, Real.sqrt_mul (turnDeriv_pos g _).le, Complex.ofReal_mul, mul_comm]
  rfl

private theorem lintegral_turnWeight (g : circleDiffeoGroup) (F : AddCircle (1 : ℝ) → ENNReal) :
    ∫⁻ x, ‖turnWeight g x‖ₑ ^ 2 * F (turnMap g x) = ∫⁻ x, F x := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine AddCircle.lintegral_enorm_sq_mul_comp (turnLift g).strictMono (turnLift g).hasDerivAt
    (turnLift g).add_one (fun t ↦ turnMap_coe (apply_circleTurnPoint g t)) (fun t ↦ ?_) F
  rw [turnWeight, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (turnDeriv_pos g t).le]
  rfl

private theorem quasiMeasurePreserving_turnMap (g : circleDiffeoGroup) :
    QuasiMeasurePreserving (turnMap g) := by
  have h : ⇑(turnMap g) = (turnLift g).toCircle := funext fun x ↦ by
    induction x using QuotientAddGroup.induction_on with | _ t
    exact turnMap_coe (apply_circleTurnPoint g t)
  exact h ▸ (turnLift g).quasiMeasurePreserving_toCircle

/-- The isometry `f ↦ √g' (f ∘ g)`, which is the inverse of the unitary of `g`. -/
private noncomputable def turnPullback (g : circleDiffeoGroup) : TurnL2 →ₗᵢ[ℂ] TurnL2 :=
  Lp.weightedComp (quasiMeasurePreserving_turnMap g)
    (continuous_turnWeight g).aestronglyMeasurable fun F _ ↦ lintegral_turnWeight g F

private theorem coeFn_turnPullback (g : circleDiffeoGroup) (f : TurnL2) :
    turnPullback g f =ᵐ[volume] fun x ↦ turnWeight g x • f (turnMap g x) :=
  Lp.coeFn_weightedComp _ _ _ f

private theorem turnPullback_one (f : TurnL2) : turnPullback 1 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_turnPullback 1 f] with x hx
  rw [hx, turnMap_one, turnWeight, turnDeriv_one, Real.sqrt_one, Complex.ofReal_one, one_smul]

private theorem turnPullback_mul (g h : circleDiffeoGroup) (f : TurnL2) :
    turnPullback (g * h) f = turnPullback h (turnPullback g f) := by
  apply Lp.ext
  filter_upwards [coeFn_turnPullback (g * h) f, coeFn_turnPullback h (turnPullback g f),
    (quasiMeasurePreserving_turnMap h).ae (coeFn_turnPullback g f)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, turnWeight_mul, turnMap_mul, mul_smul]

/-- The unitary of a diffeomorphism as an isometric equivalence. -/
private noncomputable def turnEquiv (g : circleDiffeoGroup) : TurnL2 ≃ₗᵢ[ℂ] TurnL2 :=
  { turnPullback g⁻¹ with
    invFun := turnPullback g
    left_inv := fun f ↦ by
      change turnPullback g (turnPullback g⁻¹ f) = f
      rw [← turnPullback_mul, inv_mul_cancel, turnPullback_one]
    right_inv := fun f ↦ by
      change turnPullback g⁻¹ (turnPullback g f) = f
      rw [← turnPullback_mul, mul_inv_cancel, turnPullback_one] }

private theorem turnEquiv_apply (g : circleDiffeoGroup) (f : TurnL2) :
    turnEquiv g f = turnPullback g⁻¹ f := rfl

private theorem turnEquiv_symm_apply (g : circleDiffeoGroup) (f : TurnL2) :
    (turnEquiv g).symm f = turnPullback g f := rfl

/-- The representation of the diffeomorphisms of the circle on the functions of the turn. -/
private noncomputable def diffeoUnitary : circleDiffeoGroup →* unitary (TurnL2 →L[ℂ] TurnL2) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    { toFun := turnEquiv
      map_one' := by
        ext1 f
        rw [turnEquiv_apply, inv_one, turnPullback_one]
        rfl
      map_mul' := fun g h ↦ by
        ext1 f
        change _ = turnEquiv g (turnEquiv h f)
        simp only [turnEquiv_apply, mul_inv_rev, turnPullback_mul] }

private theorem diffeoUnitary_apply (g : circleDiffeoGroup) (f : TurnL2) :
    (diffeoUnitary g : TurnL2 →L[ℂ] TurnL2) f = turnEquiv g f := rfl

/-! ### Arc projections -/

private theorem diffeoUnitary_mul_arcProjection (g : circleDiffeoGroup) (I : ProperArc) :
    (diffeoUnitary g : TurnL2 →L[ℂ] TurnL2) * arcProjection I =
      arcProjection (I.map g.val) * (diffeoUnitary g : TurnL2 →L[ℂ] TurnL2) := by
  have hset : turnMap g⁻¹ ⁻¹' {x | turnHomeo x ∈ (I : Set (OnePoint ℝ))} =
      {x | turnHomeo x ∈ (I.map g.val : Set (OnePoint ℝ))} := by
    ext x
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, turnHomeo_turnMap, ProperArc.coe_map,
      g.val.image_eq_preimage_symm]
    rfl
  ext1 f
  refine (Lp.weightedComp_indicatorCLM _ _ _ I.measurableSet_turns
    ((turnMap g⁻¹).continuous.measurable I.measurableSet_turns) f).trans ?_
  exact congrArg (· (turnEquiv g f)) (Lp.indicatorCLM_congr ℂ _
    (ProperArc.measurableSet_turns _) (EventuallyEqSet.of_eq hset))

private theorem diffeoUnitary_mul_arcProjection_compl {g : circleDiffeoGroup} {I : ProperArc}
    (h : closure {p | g.val p ≠ p} ⊆ (I : Set (OnePoint ℝ))) :
    (diffeoUnitary g : TurnL2 →L[ℂ] TurnL2) * arcProjection I.compl = arcProjection I.compl := by
  have hfix {p : OnePoint ℝ} (hp : p ∈ (I.compl : Set (OnePoint ℝ))) : g.val p = p := by
    by_contra hne
    exact disjoint_right.mp I.disjoint_compl hp (h (subset_closure hne))
  have hfix' {p : OnePoint ℝ} (hp : p ∈ (I.compl : Set (OnePoint ℝ))) : (g⁻¹).val p = p :=
    g.val.symm_apply_eq.mpr (hfix hp).symm
  have hloc (x : AddCircle (1 : ℝ)) (hx : turnHomeo x ∈ (I.compl : Set (OnePoint ℝ))) :
      turnMap g⁻¹ x = x ∧ turnDeriv g⁻¹ x = 1 := by
    induction x using QuotientAddGroup.induction_on with | _ t
    refine ⟨turnMap_coe (hfix' hx), (turnDeriv_coe continuousAt_id ?_).trans (deriv_id t)⟩
    filter_upwards [(I.compl.isOpen.preimage continuous_circleTurnPoint).mem_nhds hx] with s hs
    exact hfix' hs
  have hmap : I.compl.map g.val = I.compl := by
    apply ProperArc.ext
    rw [ProperArc.coe_map, image_congr fun p hp ↦ hfix hp, image_id']
  rw [diffeoUnitary_mul_arcProjection, hmap]
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.coeFn_indicatorCLM ℂ I.compl.measurableSet_turns (turnEquiv g f),
    Lp.coeFn_indicatorCLM ℂ I.compl.measurableSet_turns f, coeFn_turnPullback g⁻¹ f] with x h₁ h₂ h₃
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  by_cases hx : x ∈ {t | circleTurnPoint_periodic.lift t ∈ (I.compl : Set (OnePoint ℝ))}
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    refine h₃.trans ?_
    rw [(hloc x hx).1, turnWeight, (hloc x hx).2, Real.sqrt_one, Complex.ofReal_one, one_smul]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-! ### Smooth families -/

private theorem continuous_family {n : ℕ} {S : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ → ℝ}
    {h : S → circleDiffeoGroup}
    (hF : ∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t))
    (hh : ∀ (s : S) (t : ℝ), (h s).val (circleTurnPoint t) = circleTurnPoint (F s t)) :
    (Continuous fun p : S × AddCircle (1 : ℝ) ↦ turnMap (h p.1) p.2) ∧
      Continuous fun p : S × AddCircle (1 : ℝ) ↦ turnDeriv (h p.1) p.2 := by
  have h₀ := continuous_iteratedDeriv_of_contDiffAt hF 0
  have h₁ := continuous_iteratedDeriv_of_contDiffAt hF 1
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at h₀ h₁
  rw [AddCircle.continuous_prod_iff, AddCircle.continuous_prod_iff]
  refine ⟨((AddCircle.continuous_mk' 1).comp h₀).congr fun p ↦ (turnMap_coe (hh p.1 p.2)).symm,
    h₁.congr fun p ↦ (turnDeriv_coe ?_ (.of_forall (hh p.1))).symm⟩
  exact (h₀.comp (.prodMk_right p.1)).continuousAt

/-- The orientation-preserving diffeomorphisms of the circle act by unitaries on the square
integrable functions of the turn. The unitaries move the projections of the arcs, they are trivial
off an arc that contains the support, and they depend strongly continuously on the parameters of a
smooth family. `module: diffeo-unitaries.exists` -/
theorem exists_unitary_circleDiffeo : ∃ u : circleDiffeoGroup →* unitary (TurnL2 →L[ℂ] TurnL2),
    (∀ (g : circleDiffeoGroup) (I : ProperArc),
      (u g : TurnL2 →L[ℂ] TurnL2) * arcProjection I * star (u g : TurnL2 →L[ℂ] TurnL2) =
        arcProjection (I.map g.val)) ∧
    (∀ (g : circleDiffeoGroup) (I : ProperArc), closure {p | g.val p ≠ p} ⊆ (I : Set (OnePoint ℝ)) →
      (u g : TurnL2 →L[ℂ] TurnL2) * arcProjection I.compl = arcProjection I.compl) ∧
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ → ℝ) (h : S → circleDiffeoGroup),
      (∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t)) →
      (∀ (s : S) (t : ℝ), (h s).val (circleTurnPoint t) = circleTurnPoint (F s t)) →
      ∀ f, Continuous fun s : S ↦ (u (h s) : TurnL2 →L[ℂ] TurnL2) f := by
  refine ⟨diffeoUnitary, fun g I ↦ ?_, fun g I ↦ diffeoUnitary_mul_arcProjection_compl,
    fun n S F h hF hh ↦ ?_⟩
  · rw [diffeoUnitary_mul_arcProjection, mul_assoc,
      Unitary.mul_star_self_of_mem (SetLike.coe_mem _), mul_one]
  · obtain ⟨h₁, h₂⟩ := continuous_family hF hh
    refine LinearIsometryEquiv.continuous_apply_of_symm (U := fun s ↦ turnEquiv (h s)) ?_
    exact Lp.continuous_weightedComp_apply _ _ _ h₁ (Complex.continuous_ofReal.comp h₂.sqrt)

end CftAnyons
