/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleDiffeo
public import CftAnyons.Defs.UltralocalNet
import CftAnyons.ForMathlib.IsometryStrongContinuity
import CftAnyons.ForMathlib.LpWeightedComp
import CftAnyons.ForMathlib.WeightedChangeOfVariables
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The diffeomorphisms of the circle act on the square integrable functions of the turn

A diffeomorphism `g` of the circle acts on `L²(ℝ/ℤ)` by `(u(g) f)(g t) √(g'(t)) = f(t)`. This is a
unitary representation. It moves the projections of the arcs as `g` moves the arcs, it is trivial
off an arc that contains the support of `g`, and it is strongly continuous along smooth families.

In the proof `turnMap g` is the homeomorphism of `ℝ/ℤ` that `g` induces, and `turnDeriv g` is its
derivative.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace CftAnyons

/-! ### The induced homeomorphism of the turn and its derivative -/

/-- The turns are homeomorphic to the points of the circle. -/
private noncomputable def turnHomeo : AddCircle (1 : ℝ) ≃ₜ OnePoint ℝ :=
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hinj : Function.Injective circleTurnPoint_periodic.lift := by
    intro s t h
    obtain ⟨a, ha, rfl⟩ := AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ mem_univ s
    obtain ⟨b, hb, rfl⟩ := AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ mem_univ t
    exact congrArg _ (circleTurnPoint_injOn_Ico 0 ha hb h)
  have hsurj : Function.Surjective circleTurnPoint_periodic.lift := fun p ↦
    have ⟨t, ht⟩ := circleTurnPoint_surjective p
    ⟨(t : AddCircle (1 : ℝ)), ht⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)
    (continuous_circleTurnPoint.quotient_lift _)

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
private noncomputable def turnLift (g : circleDiffeoGroup) : ℝ ≃ₜ ℝ := g.2.choose

private theorem strictMono_turnLift (g : circleDiffeoGroup) : StrictMono (turnLift g) :=
  g.2.choose_spec.1

private theorem contDiff_turnLift (g : circleDiffeoGroup) : ContDiff ℝ ∞ (turnLift g) :=
  g.2.choose_spec.2.1

private theorem contDiff_turnLift_symm (g : circleDiffeoGroup) : ContDiff ℝ ∞ (turnLift g).symm :=
  g.2.choose_spec.2.2.1

private theorem turnLift_add_one (g : circleDiffeoGroup) (t : ℝ) :
    turnLift g (t + 1) = turnLift g t + 1 :=
  g.2.choose_spec.2.2.2.1 t

private theorem apply_circleTurnPoint (g : circleDiffeoGroup) (t : ℝ) :
    g.val (circleTurnPoint t) = circleTurnPoint (turnLift g t) :=
  g.2.choose_spec.2.2.2.2 t

private theorem hasDerivAt_turnLift (g : circleDiffeoGroup) (t : ℝ) :
    HasDerivAt (turnLift g) (deriv (turnLift g) t) t :=
  ((contDiff_turnLift g).differentiable (by simp) t).hasDerivAt

private theorem deriv_turnLift_pos (g : circleDiffeoGroup) (t : ℝ) : 0 < deriv (turnLift g) t := by
  refine (strictMono_turnLift g).monotone.deriv_nonneg.lt_of_ne' fun h ↦ ?_
  have hs := ((contDiff_turnLift_symm g).differentiable (by simp) (turnLift g t)).hasDerivAt
  have hid := (hs.comp t (hasDerivAt_turnLift g t)).congr_of_eventuallyEq
    (f₁ := id) (Eventually.of_forall fun s ↦ ((turnLift g).symm_apply_apply s).symm)
  rw [h, mul_zero] at hid
  exact zero_ne_one (hid.unique (hasDerivAt_id t))

private theorem periodic_deriv_turnLift (g : circleDiffeoGroup) :
    Function.Periodic (deriv (turnLift g)) 1 := fun t ↦ by
  rw [← deriv_comp_add_const, funext (turnLift_add_one g), deriv_add_const]

/-- The derivative of a diffeomorphism of the circle in turns. -/
private noncomputable def turnDeriv (g : circleDiffeoGroup) : AddCircle (1 : ℝ) → ℝ :=
  (periodic_deriv_turnLift g).lift

private theorem turnDeriv_pos (g : circleDiffeoGroup) (x : AddCircle (1 : ℝ)) :
    0 < turnDeriv g x := by
  induction x using QuotientAddGroup.induction_on with | _ t
  exact deriv_turnLift_pos g t

private theorem continuous_turnDeriv (g : circleDiffeoGroup) : Continuous (turnDeriv g) :=
  ((contDiff_turnLift g).continuous_deriv (by simp)).quotient_lift _

/-- Two maps of the line that agree modulo the integers near a point have the same derivative. -/
private theorem deriv_eq_of_circleTurnPoint {φ ψ : ℝ → ℝ} {t : ℝ} (hφ : ContinuousAt φ t)
    (hψ : ContinuousAt ψ t) (h : ∀ᶠ s in 𝓝 t, circleTurnPoint (φ s) = circleTurnPoint (ψ s)) :
    deriv φ t = deriv ψ t := by
  have hint {a b : ℝ} (hab : circleTurnPoint a = circleTurnPoint b) : ∃ n : ℤ, a - b = n := by
    have h₀ : ((a - b : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact turnHomeo.injective hab
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h₀
    exact ⟨n, by rw [← hn, zsmul_one]⟩
  obtain ⟨n, hn⟩ := hint h.self_of_nhds
  have hev : φ =ᶠ[𝓝 t] fun s ↦ ψ s + n := by
    filter_upwards [h, (hφ.sub hψ).eventually (Metric.ball_mem_nhds _ one_pos)] with s hs hd
    obtain ⟨m, hm⟩ := hint hs
    change dist (φ s - ψ s) (φ t - ψ t) < 1 at hd
    rw [hm, hn, Int.dist_cast_real] at hd
    rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt,
      Int.abs_lt_one_iff, sub_eq_zero] at hd
    rw [← hd, ← hm, add_sub_cancel]
  rw [hev.deriv_eq, deriv_add_const]

/-- The derivative in turns is that of any map of the line which describes `g` near the point. -/
private theorem turnDeriv_coe {g : circleDiffeoGroup} {φ : ℝ → ℝ} {t : ℝ} (hφ : ContinuousAt φ t)
    (h : ∀ᶠ s in 𝓝 t, g.val (circleTurnPoint s) = circleTurnPoint (φ s)) :
    turnDeriv g t = deriv φ t := by
  refine deriv_eq_of_circleTurnPoint (turnLift g).continuous.continuousAt hφ ?_
  filter_upwards [h] with s hs
  rw [← apply_circleTurnPoint, hs]

private theorem turnDeriv_one (x : AddCircle (1 : ℝ)) : turnDeriv 1 x = 1 := by
  induction x using QuotientAddGroup.induction_on with | _ t
  exact (turnDeriv_coe continuousAt_id (Eventually.of_forall fun _ ↦ rfl)).trans (deriv_id t)

private theorem turnDeriv_mul (g h : circleDiffeoGroup) (x : AddCircle (1 : ℝ)) :
    turnDeriv (g * h) x = turnDeriv g (turnMap h x) * turnDeriv h x := by
  induction x using QuotientAddGroup.induction_on with | _ t
  have hgh (s : ℝ) : (g * h).val (circleTurnPoint s) =
      circleTurnPoint ((turnLift g ∘ turnLift h) s) := by
    change g.val (h.val _) = _
    rw [apply_circleTurnPoint, apply_circleTurnPoint, Function.comp_apply]
  have hc := (hasDerivAt_turnLift g (turnLift h t)).comp t (hasDerivAt_turnLift h t)
  refine (turnDeriv_coe hc.continuousAt (Eventually.of_forall hgh)).trans (hc.deriv.trans ?_)
  rw [turnMap_coe (apply_circleTurnPoint h t)]
  rfl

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
  have h (x : AddCircle (1 : ℝ)) : ‖turnWeight g x‖ₑ ^ 2 = ENNReal.ofReal (turnDeriv g x) := by
    rw [turnWeight, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (turnDeriv_pos g x).le]
  simp only [h]
  exact AddCircle.lintegral_ofReal_mul_comp (strictMono_turnLift g) (hasDerivAt_turnLift g)
    (turnLift_add_one g) (fun t ↦ turnMap_coe (apply_circleTurnPoint g t)) (fun _ ↦ rfl) F

private theorem quasiMeasurePreserving_turnMap (g : circleDiffeoGroup) :
    QuasiMeasurePreserving (turnMap g) := by
  refine .of_lintegral_mul_comp (w := fun x ↦ ‖turnWeight g x‖ₑ ^ 2)
    (turnMap g).continuous.measurable ?_ (Eventually.of_forall fun x ↦ ?_)
    fun F _ ↦ lintegral_turnWeight g F
  · exact (continuous_turnWeight g).measurable.eNorm.pow_const 2
  · have h : turnWeight g x ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (turnDeriv_pos g x)).ne'
    simpa using h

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
  have hq : IsOpenQuotientMap (Prod.map id (↑) : S × ℝ → S × AddCircle (1 : ℝ)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  have hι : Continuous fun p : S × ℝ ↦ ((p.1 : Fin n → ℝ), p.2) := by fun_prop
  have hslice (s : S) (t : ℝ) : HasDerivAt (F s)
      (fderiv ℝ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t) (0, 1)) t :=
    (((hF s s.2 t).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_const t (s : Fin n → ℝ)).prodMk (hasDerivAt_id t))
  rw [← hq.continuous_comp_iff, ← hq.continuous_comp_iff]
  constructor
  · have heq : (fun p : S × AddCircle (1 : ℝ) ↦ turnMap (h p.1) p.2) ∘ Prod.map id (↑) =
        fun p : S × ℝ ↦ (F p.1 p.2 : AddCircle (1 : ℝ)) :=
      funext fun p ↦ turnMap_coe (hh p.1 p.2)
    rw [heq]
    refine (AddCircle.continuous_mk' 1).comp (continuous_iff_continuousAt.mpr fun p ↦ ?_)
    exact (hF p.1 p.1.2 p.2).continuousAt.comp (f := fun p : S × ℝ ↦ ((p.1 : Fin n → ℝ), p.2))
      hι.continuousAt
  · have heq : (fun p : S × AddCircle (1 : ℝ) ↦ turnDeriv (h p.1) p.2) ∘ Prod.map id (↑) =
        fun p : S × ℝ ↦ fderiv ℝ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (p.1, p.2) (0, 1) :=
      funext fun p ↦ (turnDeriv_coe (hslice p.1 p.2).continuousAt
        (Eventually.of_forall (hh p.1))).trans (hslice p.1 p.2).deriv
    rw [heq]
    refine (continuous_iff_continuousAt.mpr fun p ↦ ?_).clm_apply continuous_const
    exact ((hF p.1 p.1.2 p.2).continuousAt_fderiv (by simp)).comp
      (f := fun p : S × ℝ ↦ ((p.1 : Fin n → ℝ), p.2)) hι.continuousAt

private theorem continuous_turnPullback_toLp {S : Type*} [TopologicalSpace S]
    {h : S → circleDiffeoGroup}
    (h₁ : Continuous fun p : S × AddCircle (1 : ℝ) ↦ turnMap (h p.1) p.2)
    (h₂ : Continuous fun p : S × AddCircle (1 : ℝ) ↦ turnDeriv (h p.1) p.2)
    (k : C(AddCircle (1 : ℝ), ℂ)) :
    Continuous fun s ↦ turnPullback (h s) (ContinuousMap.toLp 2 volume ℂ k) := by
  let G (s : S) : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun x ↦ turnWeight (h s) x • k (turnMap (h s) x),
      (continuous_turnWeight _).smul (k.continuous.comp (turnMap _).continuous)⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _
    ((Complex.continuous_ofReal.comp h₂.sqrt).smul (k.continuous.comp h₁))
  refine ((ContinuousMap.toLp 2 volume ℂ).continuous.comp hG).congr fun s ↦ ?_
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (G s),
    coeFn_turnPullback (h s) (ContinuousMap.toLp 2 volume ℂ k),
    (quasiMeasurePreserving_turnMap (h s)).ae
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume k)] with x h₁ h₂ h₃
  rw [h₂, h₃]
  exact h₁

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
    refine LinearIsometryEquiv.continuous_apply_of_dense (U := fun s ↦ (turnEquiv (h s)).symm)
      (ContinuousMap.toLp_denseRange ℂ volume ℂ ENNReal.ofNat_ne_top) ?_
    rintro _ ⟨k, rfl⟩
    exact continuous_turnPullback_toLp h₁ h₂ k

end CftAnyons
