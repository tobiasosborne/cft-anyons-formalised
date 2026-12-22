/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.TwoCopyTransition
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import CftAnyons.ForMathlib.StronglyMeasurableOperator
import CftAnyons.Results.Nets.CircleDilations

/-! # Measurable families of two-copy transitions

Phases make the implementers of a smooth family of circle diffeomorphisms strongly measurable. With
the dilations of an arc and the rotations this moves one two-copy transition to all centres and all
smaller radii, measurably and covariantly under rotations. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace
open scoped ContDiff

namespace CftAnyons

open scoped HilbertTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Along a smooth family of circle diffeomorphisms, projectively continuous implementers become
strongly measurable after multiplication by suitable phases. `module: two-copy-family.borel_lift` -/
theorem exists_stronglyMeasurable_implementers [TopologicalSpace.SeparableSpace H]
    (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) (hUc : IsProjectivelyContinuous U)
    (n : ℕ) (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ → ℝ) (h : S → circleDiffeoGroup)
    (hF : ∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t))
    (hh : ∀ (s : S) (t : ℝ), (h s).val (circleTurnPoint t) = circleTurnPoint (F s t)) :
    ∃ V : S → unitary (H →L[ℂ] H),
      (∀ s, ∃ z : ℂ, ‖z‖ = 1 ∧ (V s : H →L[ℂ] H) = z • (U (h s) : H →L[ℂ] H)) ∧
      ∀ ξ, MeasureTheory.StronglyMeasurable fun s : S ↦ (V s : H →L[ℂ] H) ξ := by
  obtain ⟨c, hc, hm⟩ := exists_phase_stronglyMeasurable
    (V := fun s : S ↦ (U (h s) : H →L[ℂ] H)) fun ξ η ↦ (hUc n S F h hF hh ξ η).measurable
  refine ⟨fun s ↦ ⟨c s • (U (h s) : H →L[ℂ] H), ?_⟩, fun s ↦ ⟨c s, hc s, rfl⟩, hm⟩
  exact Unitary.smul_mem_of_mem (Unitary.mem_iff.2 ⟨by simp [Complex.conj_mul', hc s],
    by simp [Complex.mul_conj', hc s]⟩) (U (h s)).2

/-! ### Conjugation of a unitary onto two copies -/

/-- The unitary `(Q ⊗ Q) W Q*`. -/
private noncomputable def conjTwo (Q : unitary (H →L[ℂ] H)) (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    H ≃ₗᵢ[ℂ] H ⊗̂ H :=
  (Unitary.linearIsometryEquiv (star Q)).trans (W.trans
    (Unitary.linearIsometryEquiv ⟨HilbertTensor.map Q Q, HilbertTensor.map_mem_unitary Q.2 Q.2⟩))

private theorem conjTwo_apply (Q : unitary (H →L[ℂ] H)) (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) (ξ : H) :
    conjTwo Q W ξ = HilbertTensor.map (Q : H →L[ℂ] H) (Q : H →L[ℂ] H)
      (W (((star Q : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)) := rfl

private theorem conjTwo_one (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) : conjTwo 1 W = W := by
  ext ξ
  simp [conjTwo_apply]

private theorem conjTwo_mul (Q Q' : unitary (H →L[ℂ] H)) (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    conjTwo (Q * Q') W = conjTwo Q (conjTwo Q' W) := by
  ext ξ
  have hm : HilbertTensor.map ((Q * Q' : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
      ((Q * Q' : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
        (HilbertTensor.map (Q : H →L[ℂ] H) (Q : H →L[ℂ] H)).comp
          (HilbertTensor.map (Q' : H →L[ℂ] H) (Q' : H →L[ℂ] H)) :=
    HilbertTensor.map_comp _ _ _ _
  simp only [conjTwo_apply, hm, star_mul]
  rfl

private theorem conjTwo_unitary_apply (Q : unitary (H →L[ℂ] H)) (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) (ξ : H) :
    conjTwo Q W ((Q : H →L[ℂ] H) ξ) =
      HilbertTensor.map (Q : H →L[ℂ] H) (Q : H →L[ℂ] H) (W ξ) := by
  rw [conjTwo_apply]
  congr 2
  exact congr($(Unitary.star_mul_self Q).val ξ)

private theorem conjTwo_conjStarAlgEquiv (Q : unitary (H →L[ℂ] H)) (W : H ≃ₗᵢ[ℂ] H ⊗̂ H)
    (b : H →L[ℂ] H) :
    (conjTwo Q W).conjStarAlgEquiv ((Q : H →L[ℂ] H) * b * star (Q : H →L[ℂ] H)) =
      HilbertTensor.map (Q : H →L[ℂ] H) (Q : H →L[ℂ] H) * W.conjStarAlgEquiv b *
        star (HilbertTensor.map (Q : H →L[ℂ] H) (Q : H →L[ℂ] H)) := by
  have h : star (Q : H →L[ℂ] H) * ((Q : H →L[ℂ] H) * b * star (Q : H →L[ℂ] H)) * Q = b := by
    simp only [mul_assoc, Unitary.coe_star_mul_self, mul_one]
    rw [← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  change HilbertTensor.map (Q : H →L[ℂ] H) (Q : H →L[ℂ] H) * W.conjStarAlgEquiv
    (star (Q : H →L[ℂ] H) * ((Q : H →L[ℂ] H) * b * star (Q : H →L[ℂ] H)) *
      star (star (Q : H →L[ℂ] H))) * _ = _
  rw [star_star, h]
  rfl

/-- If conjugation by `Q` takes the algebras of the two shoulders and of the middle at `(x, r)` onto
those at `(x', r')`, then `(Q ⊗ Q) W Q*` is a transition at `(x', r')`. -/
private theorem isTwoCopyTransition_conjTwo {A : CircleNet H} {x r x' r' : ℝ} {h₀ : 0 < r}
    {h₁ : r < 1 / 8} (h₀' : 0 < r') (h₁' : r' < 1 / 8) {W : H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hW : A.IsTwoCopyTransition x r h₀ h₁ W) (Q : unitary (H →L[ℂ] H))
    (hl : (fun a : H →L[ℂ] H ↦ (Q : H →L[ℂ] H) * a * star (Q : H →L[ℂ] H)) ''
      (A.algebras (.ofTurnIoo (x - 1 / 8) (x - r) (by linarith) (by linarith)) :
        Set (H →L[ℂ] H)) =
      (A.algebras (.ofTurnIoo (x' - 1 / 8) (x' - r') (by linarith) (by linarith)) :
        Set (H →L[ℂ] H)))
    (hr : (fun a : H →L[ℂ] H ↦ (Q : H →L[ℂ] H) * a * star (Q : H →L[ℂ] H)) ''
      (A.algebras (.ofTurnIoo (x + r) (x + 1 / 8) (by linarith) (by linarith)) :
        Set (H →L[ℂ] H)) =
      (A.algebras (.ofTurnIoo (x' + r') (x' + 1 / 8) (by linarith) (by linarith)) :
        Set (H →L[ℂ] H)))
    (hm : (fun a : H →L[ℂ] H ↦ (Q : H →L[ℂ] H) * a * star (Q : H →L[ℂ] H)) ''
      (A.algebras (.ofTurnIoo (x - r) (x + r) (by linarith) (by linarith)) :
        Set (H →L[ℂ] H)) =
      (A.algebras (.ofTurnIoo (x' - r') (x' + r') (by linarith) (by linarith)) :
        Set (H →L[ℂ] H))) :
    A.IsTwoCopyTransition x' r' h₀' h₁' (conjTwo Q W) where
  left a ha := by
    obtain ⟨b, hb, rfl⟩ := hl.symm ▸ SetLike.mem_coe.2 ha
    rw [conjTwo_conjStarAlgEquiv, hW.left b hb]
    exact map_mul_map_one_right_mul_star Q Q b
  right a ha := by
    obtain ⟨b, hb, rfl⟩ := hr.symm ▸ SetLike.mem_coe.2 ha
    rw [conjTwo_conjStarAlgEquiv, hW.right b hb]
    exact map_mul_map_one_left_mul_star Q Q b
  middle a ha := by
    obtain ⟨b, hb, rfl⟩ := hm.symm ▸ SetLike.mem_coe.2 ha
    rw [conjTwo_conjStarAlgEquiv]
    have hsub (c : H →L[ℂ] H) (hc : c ∈ A.algebras _) := hm.subset (mem_image_of_mem _ hc)
    exact conj_mem_vonNeumannTensor Q Q hsub hsub (hW.middle b hb)

/-! ### Measurability -/

omit [CompleteSpace H] in
private theorem stronglyMeasurable_tmul {X : Type*} [MeasurableSpace X] {f g : X → H}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable fun x ↦ (HilbertTensor.tmul (f x) (g x) : H ⊗̂ H) := by
  have hc : Continuous fun p : H × H ↦ (HilbertTensor.tmul p.1 p.2 : H ⊗̂ H) := by fun_prop
  have h := hc.comp_stronglyMeasurable (hf.prodMk hg)
  exact h

omit [CompleteSpace H] in
private theorem stronglyMeasurable_map {X : Type*} [MeasurableSpace X] {a : X → H →L[ℂ] H}
    (ha : ∀ ξ, StronglyMeasurable fun x ↦ a x ξ) (ζ : H ⊗̂ H) :
    StronglyMeasurable fun x ↦ HilbertTensor.map (a x) (a x) ζ := by
  have hζ : ζ ∈ (Submodule.span ℂ
      {z : H ⊗̂ H | ∃ ξ η, HilbertTensor.tmul ξ η = z}).topologicalClosure :=
    HilbertTensor.dense_span_tmul ζ
  refine StronglyMeasurable.clm_apply_of_mem_closure_span
    (𝕜 := ℂ)
    (A := fun x ↦ HilbertTensor.map (a x) (a x)) ?_ hζ
  rintro _ ⟨ξ, η, rfl⟩
  simp only [HilbertTensor.map_tmul]
  exact stronglyMeasurable_tmul (ha ξ) (ha η)

private theorem stronglyMeasurable_conjTwo [SeparableSpace H] {X : Type*} [MeasurableSpace X]
    {Q : X → unitary (H →L[ℂ] H)} (hQ : ∀ ξ, StronglyMeasurable fun x ↦ (Q x : H →L[ℂ] H) ξ)
    {W : X → H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW : ∀ ξ, StronglyMeasurable fun x ↦ W x ξ) (ξ : H) :
    StronglyMeasurable fun x ↦ conjTwo (Q x) (W x) ξ :=
  .clm_apply_of_forall (stronglyMeasurable_map hQ)
    (.clm_apply_of_forall (A := fun x ↦ (W x : H →L[ℂ] H ⊗̂ H)) hW (.adjoint_apply hQ ξ))

/-! ### The family -/

/-- The value of an implementer at the identity is a scalar of modulus one. -/
private theorem LocalImplementers.exists_one_eq_smul {A : CircleNet H}
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (1 : H →L[ℂ] H) = z • (U 1 : H →L[ℂ] H) := by
  obtain ⟨z, hz, h⟩ := hU.projective_mul 1 1
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ one_ne_zero)
  refine ⟨z⁻¹, by simp [hz], ?_⟩
  have h' := congrArg (fun T : H →L[ℂ] H ↦ star (U 1 : H →L[ℂ] H) * T) h
  simp only [mul_one, ← mul_assoc, mul_smul_comm, Unitary.coe_star_mul_self, one_mul] at h'
  rw [h', smul_smul, inv_mul_cancel₀ hz0, one_smul]

/-- Implementers with a phase act on the algebras as the implementers do. -/
private theorem LocalImplementers.covariant_smul {A : CircleNet H}
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    {g : circleDiffeoGroup} {V : unitary (H →L[ℂ] H)} {z : ℂ} (hz : ‖z‖ = 1)
    (hV : (V : H →L[ℂ] H) = z • (U g : H →L[ℂ] H)) (I : ProperArc) :
    (fun a : H →L[ℂ] H ↦ (V : H →L[ℂ] H) * a * star (V : H →L[ℂ] H)) ''
      (A.algebras I : Set (H →L[ℂ] H)) = (A.algebras (I.map g.val) : Set (H →L[ℂ] H)) := by
  rw [← hU.covariant g I]
  have hz' : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]; norm_num
  refine image_congr fun a _ ↦ ?_
  simp only [hV, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hz', one_smul]

/-- The dilations about the turn `0` that take the radius `1 / 128` to `r`, with their lifts. -/
private theorem exists_dilation_radius :
    ∃ (F : ℝ → ℝ → ℝ) (h : Ioc (0 : ℝ) (1 / 128) → circleDiffeoGroup),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) ∧
      (∀ r t, (h r).val (circleTurnPoint t) = circleTurnPoint (F r t)) ∧
      (∀ r : Ioc (0 : ℝ) (1 / 128), StrictMono (F r)) ∧
      (∀ r, ∀ t ∈ Icc (-(1 / 128) : ℝ) (1 / 128), F r t = 128 * r * t) ∧
      (∀ r, F r (1 / 8) = 1 / 8) ∧ (∀ r, F r (-(1 / 8)) = -(1 / 8)) ∧
      (∀ r, r.val = 1 / 128 → h r = 1) ∧
      ∀ r, closure {p | (h r).val p ≠ p} ⊆ circleTurnPoint '' Ioo (-(1 / 8)) (1 / 8) := by
  obtain ⟨F, h, hadd, hF, hh, hm, hdil, hid, hone, hsupp⟩ := exists_circleDiffeo_dilation
    (a := -(1 / 8)) (u := -(1 / 128)) (c := 0) (v := 1 / 128) (b := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let s (r : Ioc (0 : ℝ) (1 / 128)) : Ioc (0 : ℝ) 1 :=
    ⟨128 * r, by linarith [r.2.1], by linarith [r.2.2]⟩
  refine ⟨fun r ↦ F (128 * r), fun r ↦ h (s r),
    hF.comp (f := fun p : ℝ × ℝ ↦ (128 * p.1, p.2)) (by fun_prop), fun r ↦ hh (s r),
    fun r ↦ hm (s r), fun r t ht ↦ (hdil (128 * r) t ht).trans (by ring),
    fun r ↦ hid _ _ ⟨le_rfl, by norm_num⟩, fun r ↦ ?_, fun r hr ↦ hone _ ?_, fun r ↦ hsupp (s r)⟩
  · have h₁ := hadd (128 * r) (-(1 / 8))
    rw [hid _ _ ⟨by norm_num, le_rfl⟩] at h₁
    linarith
  · change 128 * r.val = 1
    rw [hr]; norm_num

/-- The implementers of the dilations with measurable phases, equal to `1` at the full radius. -/
private theorem exists_dilation_implementers [SeparableSpace H] {A : CircleNet H}
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    (hUc : IsProjectivelyContinuous U) {F : ℝ → ℝ → ℝ}
    {h : Ioc (0 : ℝ) (1 / 128) → circleDiffeoGroup}
    (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2))
    (hh : ∀ r t, (h r).val (circleTurnPoint t) = circleTurnPoint (F r t))
    (hone : ∀ r, r.val = 1 / 128 → h r = 1) :
    ∃ V : Ioc (0 : ℝ) (1 / 128) → unitary (H →L[ℂ] H),
      (∀ r, ∃ z : ℂ, ‖z‖ = 1 ∧ (V r : H →L[ℂ] H) = z • (U (h r) : H →L[ℂ] H)) ∧
      (∀ r, r.val = 1 / 128 → V r = 1) ∧
      ∀ ξ, StronglyMeasurable fun r ↦ (V r : H →L[ℂ] H) ξ := by
  classical
  obtain ⟨V, hV, hm⟩ := exists_stronglyMeasurable_implementers U hUc 1
    {s | s 0 ∈ Ioc (0 : ℝ) (1 / 128)} (fun s ↦ F (s 0)) (fun s ↦ h ⟨s.1 0, s.2⟩)
    (fun s _ t ↦ (hF.comp (f := fun p : (Fin 1 → ℝ) × ℝ ↦ (p.1 0, p.2)) (by fun_prop)).contDiffAt)
    fun s ↦ hh ⟨s.1 0, s.2⟩
  let ι (r : Ioc (0 : ℝ) (1 / 128)) : {s : Fin 1 → ℝ | s 0 ∈ Ioc (0 : ℝ) (1 / 128)} :=
    ⟨fun _ ↦ r, r.2⟩
  have hι : Measurable ι := by
    exact Measurable.subtype_mk (Measurable.of_eval fun _ ↦ measurable_subtype_coe)
  refine ⟨fun r ↦ if r.val = 1 / 128 then 1 else V (ι r), fun r ↦ ?_, fun r hr ↦ ite_eq_left hr,
    fun ξ ↦ ?_⟩
  · dsimp only
    split_ifs with hr
    · rw [hone r hr]
      exact hU.exists_one_eq_smul
    · exact hV (ι r)
  · dsimp only
    have hs : MeasurableSet {r : Ioc (0 : ℝ) (1 / 128) | r.val = 1 / 128} :=
      measurable_subtype_coe (measurableSet_singleton _)
    have hite : StronglyMeasurable fun r : Ioc (0 : ℝ) (1 / 128) ↦
        if r.val = 1 / 128 then ξ else (V (ι r) : H →L[ℂ] H) ξ :=
      .ite hs stronglyMeasurable_const ((hm ξ).comp_measurable hι)
    convert hite using 2 with r
    split_ifs <;> rfl

-- The binder `hr` belongs to the declared interface type, although it is not referred to.
set_option linter.unusedVariables false in
/-- **Families of two-copy transitions.** One transition at the centre `0` and radius `1 / 128`
gives transitions at all centres and all smaller radii, by dilating and rotating. They are strongly
measurable in centre and radius together and covariant under rotations.
`module: two-copy-family.family` -/
theorem exists_twoCopyTransition_family [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) (hU : LocalImplementers A circleDiffeoGroup U)
    (hUc : IsProjectivelyContinuous U)
    (R : ℝ → unitary (H →L[ℂ] H)) (hR : A.IsRotationCovariant R)
    (W₀ : H ≃ₗᵢ[ℂ] H ⊗̂ H)
    (hW₀ : A.IsTwoCopyTransition 0 (1 / 128) (by norm_num) (by norm_num) W₀) :
    ∃ (h : Ioc (0 : ℝ) (1 / 128) → circleDiffeoGroup)
      (W : ℝ → Ioc (0 : ℝ) (1 / 128) → H ≃ₗᵢ[ℂ] H ⊗̂ H),
      (∀ r, closure {p | (h r).val p ≠ p} ⊆
        (ProperArc.ofTurnIoo (-(1 / 8)) (1 / 8) (by norm_num) (by norm_num) : Set (OnePoint ℝ))) ∧
      (∀ r, ∀ t ∈ Icc (-(1 / 128) : ℝ) (1 / 128),
        (h r).val (circleTurnPoint t) = circleTurnPoint (128 * r * t)) ∧
      (∀ r (hr : r.val = 1 / 128), h r = 1 ∧ W 0 r = W₀) ∧
      (∀ x (r : Ioc (0 : ℝ) (1 / 128)),
        A.IsTwoCopyTransition x r r.2.1 (r.2.2.trans_lt (by norm_num)) (W x r)) ∧
      (∀ r, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ξ, W 0 r ((U (h r) : H →L[ℂ] H) ξ) =
        z • HilbertTensor.map (U (h r) : H →L[ℂ] H) (U (h r) : H →L[ℂ] H) (W₀ ξ)) ∧
      (∀ ξ, MeasureTheory.StronglyMeasurable fun p : ℝ × Ioc (0 : ℝ) (1 / 128) ↦ W p.1 p.2 ξ) ∧
      (∀ u x r ξ, W (x + u) r ((R u : H →L[ℂ] H) ξ) =
        HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (W x r ξ)) := by
  obtain ⟨F, h, hF, hh, hmono, hdil, hright, hleft, hone, hsupp⟩ := exists_dilation_radius
  obtain ⟨V, hV, hV1, hVm⟩ := exists_dilation_implementers hU hUc hF hh hone
  have hW0 (r : Ioc (0 : ℝ) (1 / 128)) : conjTwo (R 0) (conjTwo (V r) W₀) = conjTwo (V r) W₀ := by
    rw [hR.map_zero, conjTwo_one]
  -- the images of the shoulders and of the middle under the dilation
  have harc (r : Ioc (0 : ℝ) (1 / 128)) {a b a' b' : ℝ} (hab : a < b) (hb : b < a + 1)
      (hab' : a' < b') (hb' : b' < a' + 1) (ha : F r a = a') (hb₂ : F r b = b') :
      (fun T : H →L[ℂ] H ↦ (V r : H →L[ℂ] H) * T * star (V r : H →L[ℂ] H)) ''
        (A.algebras (.ofTurnIoo a b hab hb) : Set (H →L[ℂ] H)) =
          (A.algebras (.ofTurnIoo a' b' hab' hb') : Set (H →L[ℂ] H)) := by
    subst ha hb₂
    obtain ⟨z, hz, hVz⟩ := hV r
    rw [hU.covariant_smul hz hVz, ProperArc.map_ofTurnIoo (h r).val (hmono r)
      (hF.comp (contDiff_const.prodMk contDiff_id)).continuous (hh r) hab hb hb']
  have hdilr (r : Ioc (0 : ℝ) (1 / 128)) : F r (1 / 128) = r := by
    rw [hdil r _ ⟨by norm_num, le_rfl⟩]; ring
  have hdill (r : Ioc (0 : ℝ) (1 / 128)) : F r (-(1 / 128)) = -r := by
    rw [hdil r _ ⟨le_rfl, by norm_num⟩]; ring
  have htrans₀ (r : Ioc (0 : ℝ) (1 / 128)) : A.IsTwoCopyTransition 0 r r.2.1
      (r.2.2.trans_lt (by norm_num)) (conjTwo (V r) W₀) := by
    refine isTwoCopyTransition_conjTwo _ _ hW₀ (V r) (harc r _ _ _ _ ?_ ?_) (harc r _ _ _ _ ?_ ?_)
      (harc r _ _ _ _ ?_ ?_)
    all_goals simp only [zero_sub, zero_add, hdilr, hdill, hleft, hright]
  have hrot (x : ℝ) {a b a' b' : ℝ} (hab : a < b) (hb : b < a + 1)
      (hab' : a' < b') (hb' : b' < a' + 1) (ha : a + x = a') (hb₂ : b + x = b') :
      (fun T : H →L[ℂ] H ↦ (R x : H →L[ℂ] H) * T * star (R x : H →L[ℂ] H)) ''
        (A.algebras (.ofTurnIoo a b hab hb) : Set (H →L[ℂ] H)) =
          (A.algebras (.ofTurnIoo a' b' hab' hb') : Set (H →L[ℂ] H)) := by
    subst ha hb₂
    rw [hR.covariant, ProperArc.mobiusRot_smul_ofTurnIoo]
  refine ⟨h, fun x r ↦ conjTwo (R x) (conjTwo (V r) W₀), hsupp, fun r t ht ↦ ?_, fun r hr ↦
    ⟨hone r hr, ?_⟩, fun x r ↦ ?_, fun r ↦ ?_, ?_, fun u x r ξ ↦ ?_⟩
  · rw [hh, hdil r t ht]
  · simp only [hR.map_zero, hV1 r hr, conjTwo_one]
  · exact isTwoCopyTransition_conjTwo _ _ (htrans₀ r) (R x)
      (hrot x _ _ _ _ (by ring) (by ring)) (hrot x _ _ _ _ (by ring) (by ring))
      (hrot x _ _ _ _ (by ring) (by ring))
  · obtain ⟨z, hz, hVz⟩ := hV r
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ one_ne_zero)
    refine ⟨z, hz, fun ξ ↦ smul_right_injective _ hz0 ?_⟩
    have h₁ := conjTwo_unitary_apply (V r) W₀ ξ
    have h₂ : HilbertTensor.map (V r : H →L[ℂ] H) (V r : H →L[ℂ] H) =
        z • z • HilbertTensor.map (U (h r) : H →L[ℂ] H) (U (h r) : H →L[ℂ] H) :=
      HilbertTensor.ext_tmul fun x y ↦ by simp [hVz]
    rw [h₂, hVz] at h₁
    simpa [hW0] using h₁
  · exact stronglyMeasurable_conjTwo
      (fun ξ ↦ (hR.continuous ξ).stronglyMeasurable.comp_measurable measurable_fst)
      (stronglyMeasurable_conjTwo (fun ξ ↦ (hVm ξ).comp_measurable measurable_snd)
        fun _ ↦ stronglyMeasurable_const)
  · simp only [add_comm x u, hR.map_add, conjTwo_mul, conjTwo_unitary_apply]

end CftAnyons
