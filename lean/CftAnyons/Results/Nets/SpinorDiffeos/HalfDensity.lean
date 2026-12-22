/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleDiffeo
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.ForMathlib.Ell2Basis
public import CftAnyons.ForMathlib.UnitAddCircleDiffeoLift
import CftAnyons.Defs.CircleDiffeoLift
import CftAnyons.ForMathlib.FourierHilbertBasisVolume
import CftAnyons.ForMathlib.IsometryRestrictHom
import CftAnyons.ForMathlib.IsometryStrongContinuity
import CftAnyons.ForMathlib.LpWeightedCompContinuity
import CftAnyons.Results.Nets.MajoranaOneParticle

/-!
# Lifts of circle diffeomorphisms act on the one-particle space of the real fermion

A real antiperiodic function `F t = exp (π i t) * f t` is a half-density on the double cover of the
circle. A lift `φ` of a circle diffeomorphism sends it to `F'` with `F' (φ t) * √(φ' t) = F t`. In
terms of the periodic function `f`, the inverse of this map is `f ↦ w * (f ∘ φ)` with the weight
`w t = √(φ' t) * exp (π i (φ t - t))`. These maps are unitary, they keep the reality condition, and
they form a representation of the group of the lifts in which the translation by one acts as `-1`.
So they act on the one-particle vectors by real-linear isometries. The antilinear part of such an
isometry has oscillatory integrals as matrix entries.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UnitAddCircle
open scoped ComplexConjugate ContDiff

namespace CftAnyons

private instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### The weight -/

/-- The weight `√(φ' t) * exp (π i (φ t - t))` in the coordinate of the line. -/
private noncomputable def lineWeight (φ : DiffeoLift) (t : ℝ) : ℂ :=
  √(deriv φ.val t) * Complex.exp (Real.pi * Complex.I * (φ.val t - t))

private theorem periodic_lineWeight (φ : DiffeoLift) : Function.Periodic (lineWeight φ) 1 :=
  fun t ↦ by
    rw [lineWeight, φ.periodic_deriv, φ.add_one, Complex.ofReal_add, Complex.ofReal_add,
      add_sub_add_right_eq_sub, lineWeight]

private noncomputable def spinWeight (φ : DiffeoLift) : UnitAddCircle → ℂ :=
  (periodic_lineWeight φ).lift

private theorem spinWeight_coe (φ : DiffeoLift) (t : ℝ) : spinWeight φ t =
    √(deriv φ.val t) * Complex.exp (Real.pi * Complex.I * (φ.val t - t)) := rfl

private theorem continuous_spinWeight (φ : DiffeoLift) : Continuous (spinWeight φ) := by
  have h₀ := φ.contDiff.continuous
  have h₁ := φ.contDiff.continuous_deriv (by simp)
  have h : Continuous (lineWeight φ) := by
    unfold lineWeight
    fun_prop
  exact h.quotient_lift _

private theorem norm_spinWeight_sq (φ : DiffeoLift) (t : ℝ) :
    ‖spinWeight φ t‖ ^ 2 = deriv φ.val t := by
  have h : (Real.pi * Complex.I * (φ.val t - t) : ℂ) =
      (Real.pi * (φ.val t - t) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [spinWeight_coe, norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (φ.deriv_pos t).le]

private theorem spinWeight_one (x : UnitAddCircle) : spinWeight 1 x = 1 := by
  induction x using QuotientAddGroup.induction_on with | _ t
  refine (spinWeight_coe 1 t).trans ?_
  rw [DiffeoLift.deriv_one]
  simp

private theorem spinWeight_mul (φ ψ : DiffeoLift) (x : UnitAddCircle) :
    spinWeight (φ * ψ) x = spinWeight ψ x * spinWeight φ (ψ.toCircle x) := by
  induction x using QuotientAddGroup.induction_on with | _ t
  refine (spinWeight_coe _ t).trans (.trans ?_
    (congrArg₂ (· * ·) (spinWeight_coe ψ t) (spinWeight_coe φ (ψ.val t))).symm)
  rw [DiffeoLift.deriv_mul, Real.sqrt_mul (φ.deriv_pos _).le, DiffeoLift.mul_apply,
    mul_mul_mul_comm, ← Complex.exp_add, Complex.ofReal_mul, mul_comm (√(deriv ψ.val t) : ℂ)]
  ring_nf

/-- The weight of an integer translation is a sign. -/
private theorem spinWeight_translation (k : ℤ) (x : UnitAddCircle) :
    spinWeight (.translation k) x = ((k.negOnePow : ℤ) : ℂ) := by
  induction x using QuotientAddGroup.induction_on with | _ t
  refine (spinWeight_coe _ t).trans ?_
  have hd : deriv (DiffeoLift.translation k).val t = 1 :=
    ((hasDerivAt_id t).add_const (k : ℝ)).deriv
  have he : (Real.pi * Complex.I * ((DiffeoLift.translation k).val t - t) : ℂ) =
      k * (Real.pi * Complex.I) := by
    rw [DiffeoLift.translation_apply]
    push_cast
    ring
  rw [hd, he, Complex.exp_int_mul, Complex.exp_pi_mul_I, Real.sqrt_one, Complex.ofReal_one, one_mul,
    Int.cast_negOnePow]

/-! ### The unitaries on the functions of the turn -/

/-- The isometry `f ↦ w * (f ∘ φ)` for a lift `φ` with its weight `w`. -/
private noncomputable def spinPullback (φ : DiffeoLift) : TurnL2 →ₗᵢ[ℂ] TurnL2 :=
  Lp.weightedComp φ.quasiMeasurePreserving_toCircle (continuous_spinWeight φ).aestronglyMeasurable
    fun F _ ↦ AddCircle.lintegral_enorm_sq_mul_comp φ.strictMono φ.hasDerivAt φ.add_one
      φ.toCircle_coe (norm_spinWeight_sq φ) F

private theorem coeFn_spinPullback (φ : DiffeoLift) (f : TurnL2) :
    spinPullback φ f =ᵐ[volume] fun x ↦ spinWeight φ x * f (φ.toCircle x) :=
  Lp.coeFn_weightedComp _ _ _ f

private theorem spinPullback_one (f : TurnL2) : spinPullback 1 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_spinPullback 1 f] with x hx
  rw [hx, spinWeight_one, DiffeoLift.toCircle_one, one_mul]

private theorem spinPullback_mul (φ ψ : DiffeoLift) (f : TurnL2) :
    spinPullback (φ * ψ) f = spinPullback ψ (spinPullback φ f) := by
  apply Lp.ext
  filter_upwards [coeFn_spinPullback (φ * ψ) f, coeFn_spinPullback ψ (spinPullback φ f),
    ψ.quasiMeasurePreserving_toCircle.ae (coeFn_spinPullback φ f)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, spinWeight_mul, DiffeoLift.toCircle_mul, mul_assoc]

/-- The unitary representation of the lifts on the functions of the turn. -/
private noncomputable def spinUnitary : DiffeoLift →* (TurnL2 ≃ₗᵢ[ℂ] TurnL2) where
  toFun φ :=
    { spinPullback φ⁻¹ with
      invFun := spinPullback φ
      left_inv := fun f ↦ by
        change spinPullback φ (spinPullback φ⁻¹ f) = f
        rw [← spinPullback_mul, inv_mul_cancel, spinPullback_one]
      right_inv := fun f ↦ by
        change spinPullback φ⁻¹ (spinPullback φ f) = f
        rw [← spinPullback_mul, mul_inv_cancel, spinPullback_one] }
  map_one' := by
    ext1 f
    change spinPullback 1⁻¹ f = f
    rw [inv_one, spinPullback_one]
  map_mul' φ ψ := by
    ext1 f
    change spinPullback (φ * ψ)⁻¹ f = spinPullback φ⁻¹ (spinPullback ψ⁻¹ f)
    rw [mul_inv_rev, spinPullback_mul]

/-- The unitaries keep the reality condition. -/
private theorem conj_spinPullback {f : TurnL2}
    (hf : ∀ᵐ t, starRingEnd ℂ (f t) = fourier (1 : ℤ) t * f t) (φ : DiffeoLift) :
    ∀ᵐ t, starRingEnd ℂ (spinPullback φ f t) = fourier (1 : ℤ) t * spinPullback φ f t := by
  filter_upwards [coeFn_spinPullback φ f, φ.quasiMeasurePreserving_toCircle.ae hf] with x h₁ h₂
  rw [h₁, map_mul, h₂, ← mul_assoc, ← mul_assoc]
  congr 1
  induction x using QuotientAddGroup.induction_on with | _ t
  change conj (spinWeight φ (t : UnitAddCircle)) * fourier 1 ((φ.val t : ℝ) : UnitAddCircle) =
    fourier 1 (t : UnitAddCircle) * spinWeight φ (t : UnitAddCircle)
  rw [spinWeight_coe, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, fourier_coe_apply,
    fourier_coe_apply, mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

/-! ### The real-linear representation on the one-particle vectors -/

/-- The function of the turn with a given one-particle vector. -/
private noncomputable def turnFun : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2 :=
  exists_isMajoranaVector_iff.choose

private theorem isMajoranaVector_iff_turnFun (f : TurnL2) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    IsMajoranaVector f x ↔ turnFun x = f :=
  exists_isMajoranaVector_iff.choose_spec.1 f x

private theorem isMajoranaVector_turnFun (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    IsMajoranaVector (turnFun x) x :=
  (isMajoranaVector_iff_turnFun _ x).mpr rfl

private theorem exists_spinRep :
    ∃ R : DiffeoLift →* (lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
      ∀ φ x, turnFun (R φ x) = spinUnitary φ (turnFun x) :=
  turnFun.exists_monoidHom_apply_eq spinUnitary fun φ x ↦
    exists_isMajoranaVector_iff.choose_spec.2 _ (conj_spinPullback (isMajoranaVector_turnFun x).1 φ⁻¹)

/-- The representation of the lifts on the one-particle vectors. -/
private noncomputable def spinRep :
    DiffeoLift →* (lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  exists_spinRep.choose

private theorem turnFun_spinRep (φ : DiffeoLift) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    turnFun (spinRep φ x) = spinPullback φ⁻¹ (turnFun x) :=
  exists_spinRep.choose_spec φ x

/-- The representation is strongly continuous along families of lifts that are jointly continuous
with their derivatives. -/
private theorem continuous_spinRep {S : Type*} [TopologicalSpace S] {φ : S → DiffeoLift}
    (h₀ : Continuous fun p : S × ℝ ↦ (φ p.1).val p.2)
    (h₁ : Continuous fun p : S × ℝ ↦ deriv (φ p.1).val p.2) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Continuous fun s ↦ spinRep (φ s) x := by
  refine LinearIsometryEquiv.continuous_apply_of_symm (U := fun s ↦ spinRep (φ s)) (fun y ↦ ?_) x
  rw [← turnFun.isometry.comp_continuous_iff]
  have h (s : S) : turnFun ((spinRep (φ s)).symm y) = spinPullback (φ s) (turnFun y) := by
    conv_rhs => rw [← inv_inv (φ s), ← turnFun_spinRep, map_inv]
    rfl
  refine Continuous.congr ?_ fun s ↦ (h s).symm
  refine Lp.continuous_weightedComp_apply _ _ _ ?_ ?_ (turnFun y)
  · exact AddCircle.continuous_prod_iff.mpr ((AddCircle.continuous_mk' 1).comp h₀)
  · refine AddCircle.continuous_prod_iff.mpr
      ((Continuous.congr ?_) fun p ↦ (spinWeight_coe (φ p.1) p.2).symm)
    fun_prop

/-- The map of the turns modulo one that a lift induces is the given map of the circle. -/
private theorem lift_toCircle {g : circleDiffeoGroup} {φ : DiffeoLift}
    (hφ : ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (φ.val t)) (x : UnitAddCircle) :
    circleTurnPoint_periodic.lift (φ.toCircle x) = g.val (circleTurnPoint_periodic.lift x) := by
  induction x using QuotientAddGroup.induction_on with | _ t
  exact (hφ t).symm

private theorem lift_inv {g : circleDiffeoGroup} {φ : DiffeoLift}
    (hφ : ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (φ.val t)) (t : ℝ) :
    (g⁻¹).val (circleTurnPoint t) = circleTurnPoint ((φ⁻¹).val t) := by
  apply g.val.injective
  change g.val (g.val.symm _) = g.val (circleTurnPoint (φ.val.symm t))
  rw [hφ, g.val.apply_symm_apply, φ.val.apply_symm_apply]

/-- The representation moves the localisation of a vector forward. -/
private theorem spinRep_mem {g : circleDiffeoGroup} {φ : DiffeoLift}
    (hφ : ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (φ.val t)) {S : Set (OnePoint ℝ)}
    {x : lp (fun _ : ℕ ↦ ℂ) 2} (hx : x ∈ majoranaSpace S) :
    spinRep φ x ∈ majoranaSpace (g.val '' S) := by
  rw [mem_majoranaSpace_iff_ae isMajoranaVector_iff_turnFun, turnFun_spinRep]
  filter_upwards [coeFn_spinPullback φ⁻¹ (turnFun x), (φ⁻¹).quasiMeasurePreserving_toCircle.ae
    ((mem_majoranaSpace_iff_ae isMajoranaVector_iff_turnFun).mp hx)] with t h₁ h₂ ht
  rw [h₁, h₂, mul_zero]
  rw [lift_toCircle (lift_inv hφ)]
  exact fun h ↦ ht ⟨_, h, g.val.apply_symm_apply _⟩

private theorem spinRep_mem_iff {g : circleDiffeoGroup} {φ : DiffeoLift}
    (hφ : ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (φ.val t)) {S : Set (OnePoint ℝ)}
    {x : lp (fun _ : ℕ ↦ ℂ) 2} :
    spinRep φ x ∈ majoranaSpace (g.val '' S) ↔ x ∈ majoranaSpace S := by
  refine ⟨fun h ↦ ?_, spinRep_mem hφ⟩
  have h' := spinRep_mem (lift_inv hφ) h
  have hS : (g⁻¹).val '' (g.val '' S) = S := g.val.toEquiv.symm_image_image S
  rwa [hS, map_inv, LinearIsometryEquiv.inv_def, LinearIsometryEquiv.symm_apply_apply] at h'

/-- If the weight and the map of a lift are a sign and the identity where `f` does not vanish, then
the lift multiplies `f` by the sign. -/
private theorem spinRep_eq_smul {φ : DiffeoLift} {σ : ℤˣ} {x : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : ∀ᵐ t, spinWeight φ⁻¹ t * turnFun x ((φ⁻¹).toCircle t) = ((σ : ℤ) : ℂ) * turnFun x t) :
    spinRep φ x = σ • x := by
  apply turnFun.injective
  rw [turnFun_spinRep, Units.smul_def, map_zsmul]
  apply Lp.ext
  rw [← Int.cast_smul_eq_zsmul ℂ]
  filter_upwards [h, coeFn_spinPullback φ⁻¹ (turnFun x),
    Lp.coeFn_smul ((σ : ℤ) : ℂ) (turnFun x)] with t h₁ h₂ h₃
  rw [h₂, h₁, h₃, Pi.smul_apply, smul_eq_mul]

/-- Two lifts that differ by an integer act by the same map up to a sign. -/
private theorem spinRep_sign {φ ψ : DiffeoLift} {k : ℤ} (h : ∀ t, φ.val t = ψ.val t + k) :
    ∃ σ : ℤˣ, ∀ x, spinRep φ x = σ • spinRep ψ x := by
  have hφ : φ = .translation k * ψ := Subtype.ext (Homeomorph.ext h)
  have hinv : (DiffeoLift.translation k)⁻¹ = .translation (-k) :=
    inv_eq_of_mul_eq_one_left (Subtype.ext (Homeomorph.ext fun t ↦ by
      change t + (k : ℝ) + ((-k : ℤ) : ℝ) = t
      simp))
  refine ⟨(-k).negOnePow, fun x ↦ ?_⟩
  rw [hφ, map_mul]
  refine spinRep_eq_smul (.of_forall fun t ↦ ?_)
  rw [hinv, spinWeight_translation]
  congr 2
  induction t using QuotientAddGroup.induction_on with | _ t
  change ((t + ((-k : ℤ) : ℝ) : ℝ) : UnitAddCircle) = t
  simp

/-- A lift of a circle diffeomorphism that fixes the points of an open connected set acts as a sign
on the vectors that are localised in this set. -/
private theorem spinRep_trivial {g : circleDiffeoGroup} {φ : DiffeoLift}
    (hφ : ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (φ.val t)) {J : Set (OnePoint ℝ)}
    (hJ : IsOpen J) (hJ' : IsPreconnected J) (hfix : ∀ p ∈ J, g.val p = p) :
    ∃ σ : ℤˣ, ∀ x ∈ majoranaSpace J, spinRep φ x = σ • x := by
  have hψ := lift_inv hφ
  have hfix' (p : OnePoint ℝ) (hp : p ∈ J) : (g⁻¹).val p = p :=
    g.val.symm_apply_eq.mpr (hfix p hp).symm
  have hK : IsPreconnected (circleTurnPoint_periodic.lift ⁻¹' J) :=
    (isHomeomorph_lift_circleTurnPoint.homeomorph _).isPreconnected_preimage.mpr hJ'
  have hsq : EqOn (spinWeight φ⁻¹ ^ 2) 1 (circleTurnPoint_periodic.lift ⁻¹' J) := by
    intro x hx
    induction x using QuotientAddGroup.induction_on with | _ t
    have hev : ∀ᶠ s in 𝓝 t, circleTurnPoint ((φ⁻¹).val s) = circleTurnPoint (id s) := by
      filter_upwards [(hJ.preimage continuous_circleTurnPoint).mem_nhds hx] with s hs
      rw [← hψ, hfix' _ hs, id]
    obtain ⟨k, hk⟩ := exists_int_of_circleTurnPoint_eq hev.self_of_nhds
    have hd : deriv (φ⁻¹).val t = 1 := (deriv_eq_of_circleTurnPoint_comp_eq
      (φ⁻¹).val.continuous.continuousAt continuousAt_id hev).trans (deriv_id t)
    have he : (2 : ℕ) * (Real.pi * Complex.I * (((t + k : ℝ) : ℂ) - t)) =
        k * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    change spinWeight φ⁻¹ (t : UnitAddCircle) ^ 2 = 1
    rw [spinWeight_coe, hd, hk, id, Real.sqrt_one, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul,
      he, Complex.exp_int_mul_two_pi_mul_I]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, ∀ x ∈ circleTurnPoint_periodic.lift ⁻¹' J,
      spinWeight φ⁻¹ x = ((σ : ℤ) : ℂ) := by
    obtain h | h := hK.eq_one_or_eq_neg_one_of_sq_eq (continuous_spinWeight φ⁻¹).continuousOn hsq
    · exact ⟨1, fun x hx ↦ by simp [h hx]⟩
    · exact ⟨-1, fun x hx ↦ by simp [h hx]⟩
  refine ⟨σ, fun x hx ↦ spinRep_eq_smul ?_⟩
  have hx' := (mem_majoranaSpace_iff_ae isMajoranaVector_iff_turnFun).mp hx
  filter_upwards [hx', (φ⁻¹).quasiMeasurePreserving_toCircle.ae hx'] with t h₁ h₂
  have hp := lift_toCircle hψ t
  by_cases ht : circleTurnPoint_periodic.lift t ∈ J
  · rw [hσ t ht, isHomeomorph_lift_circleTurnPoint.injective (hp.trans (hfix' _ ht))]
  · rw [h₁ ht, h₂ fun h ↦ ht ?_, mul_zero, mul_zero]
    rw [hp] at h
    rwa [(g⁻¹).val.injective (hfix' _ h)] at h

/-! ### The antilinear part -/

/-- The antilinear part of a lift has oscillatory integrals as matrix entries. -/
private theorem spinRep_antilinear_apply (φ : DiffeoLift) (n m : ℕ) :
    (spinRep φ (ell2Basis ℕ n) + Complex.I • spinRep φ (Complex.I • ell2Basis ℕ n) :
      lp (fun _ : ℕ ↦ ℂ) 2) m =
      2 * ∫ t in (0 : ℝ)..1, (√(deriv φ.val t) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        ((n + 1 / 2 : ℝ) * t + (m + 1 / 2 : ℝ) * φ.val t)) := by
  obtain ⟨b, hb, hb'⟩ := AddCircle.exists_hilbertBasis_ae_eq_fourier
  -- the coordinates of a one-particle vector are inner products with the characters
  have hcoord (x : lp (fun _ : ℕ ↦ ℂ) 2) : x m = √2 * conj (inner ℂ (b m) (turnFun x)) := by
    rw [← b.repr_apply_apply, hb]
    exact (isMajoranaVector_turnFun x).2 m
  -- the antilinear part of a basis vector is a character with a negative index
  have hbasis : turnFun (ell2Basis ℕ n) - Complex.I • turnFun (Complex.I • ell2Basis ℕ n) =
      (√2 : ℂ) • b (-n - 1 : ℤ) := by
    sorry
  sorry

end CftAnyons
