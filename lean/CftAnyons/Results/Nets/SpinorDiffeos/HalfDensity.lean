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
import CftAnyons.ForMathlib.HalfDensityUnitary
import CftAnyons.ForMathlib.IsometryRestrictHom
import CftAnyons.ForMathlib.IsometryStrongContinuity
import CftAnyons.Results.Nets.MajoranaOneParticle

/-!
# Lifts of circle diffeomorphisms act on the one-particle space of the real fermion

The unitaries `spinUnitary φ` of the lifts `φ` keep the functions `f` of the turn for which
`exp (π i t) * f t` is real. So the lifts act on the one-particle vectors by real-linear isometries.
The antilinear part of such an isometry has oscillatory integrals as matrix entries.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UnitAddCircle
open UnitAddCircle.DiffeoLift (spinWeight spinWeight_coe continuous_spinWeight spinPullback
  coeFn_spinPullback spinPullback_one spinPullback_mul spinUnitary conj_spinPullback
  spinWeight_translation continuous_spinPullback_apply)
open scoped ComplexConjugate

namespace CftAnyons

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
    exists_isMajoranaVector_iff.choose_spec.2 _
      (conj_spinPullback (isMajoranaVector_turnFun x).1 φ⁻¹)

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
  exact (continuous_spinPullback_apply h₀ h₁ (turnFun y)).congr fun s ↦ (h s).symm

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
    rw [spinWeight_coe, hd, hk, id, Real.sqrt_one, Complex.ofReal_one, one_mul,
      ← Complex.exp_nat_mul, he, Complex.exp_int_mul_two_pi_mul_I]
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
    have h₁ := isMajoranaVector_turnFun (ell2Basis ℕ n)
    have h₂ := isMajoranaVector_turnFun (Complex.I • ell2Basis ℕ n)
    have hsingle (l : ℕ) : (ell2Basis ℕ n) l = if l = n then 1 else 0 := by
      rw [ell2Basis_apply, lp.single_apply, Pi.single_apply]
    have hI (l : ℕ) : (Complex.I • ell2Basis ℕ n : lp (fun _ : ℕ ↦ ℂ) 2) l =
        Complex.I * if l = n then 1 else 0 := by
      rw [lp.coeFn_smul, Pi.smul_apply, hsingle, smul_eq_mul]
    have h2 : (√2 : ℂ) * √2 = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    apply b.repr.injective
    ext k
    have hl : b.repr (turnFun (ell2Basis ℕ n) - Complex.I • turnFun (Complex.I • ell2Basis ℕ n)) k =
        fourierCoeff (turnFun (ell2Basis ℕ n)) k -
          Complex.I * fourierCoeff (turnFun (Complex.I • ell2Basis ℕ n)) k := by
      rw [← hb, ← hb, b.repr.map_sub, b.repr.map_smul]
      rfl
    have hr : b.repr ((√2 : ℂ) • b (-n - 1 : ℤ)) k = √2 * if k = -n - 1 then 1 else 0 := by
      rw [b.repr.map_smul, b.repr_self, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
        Pi.single_apply, smul_eq_mul]
    rw [hl, hr]
    obtain ⟨l, rfl | rfl⟩ : ∃ l : ℕ, k = l ∨ k = -l - 1 := by
      obtain l | l := k
      · exact ⟨l, .inl rfl⟩
      · exact ⟨l, .inr (by rw [Int.negSucc_eq]; ring)⟩
    · rw [h₁.fourierCoeff_natCast, h₂.fourierCoeff_natCast, hsingle, hI,
        ite_eq_right (show (l : ℤ) ≠ -n - 1 by omega)]
      split_ifs
      · simp only [mul_one, mul_zero, map_one, Complex.conj_I]
        linear_combination (√2 : ℂ)⁻¹ * Complex.I_sq
      · simp
    · rw [h₁.fourierCoeff_neg_sub_one, h₂.fourierCoeff_neg_sub_one, hsingle, hI]
      by_cases hln : l = n
      · simp only [hln, ite_true]
        have : (√2 : ℂ) ≠ 0 := by simp
        field_simp
        linear_combination -h2 - Complex.I_sq
      · rw [ite_eq_right hln, ite_eq_right (by omega)]
        simp
  have hflip (u v : TurnL2) : inner ℂ (spinPullback φ⁻¹ u) v = inner ℂ u (spinPullback φ v) := by
    rw [← (spinPullback φ).inner_map_map, ← spinPullback_mul, inv_mul_cancel, spinPullback_one]
  calc (spinRep φ (ell2Basis ℕ n) + Complex.I • spinRep φ (Complex.I • ell2Basis ℕ n) :
      lp (fun _ : ℕ ↦ ℂ) 2) m
    _ = √2 * conj (inner ℂ (b m) (spinPullback φ⁻¹ (turnFun (ell2Basis ℕ n) -
          Complex.I • turnFun (Complex.I • ell2Basis ℕ n)))) := by
      rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, hcoord, hcoord,
        turnFun_spinRep, turnFun_spinRep, map_sub, (spinPullback φ⁻¹).map_smul, inner_sub_right,
        inner_smul_right,
        map_sub, map_mul, Complex.conj_I, smul_eq_mul]
      ring
    _ = 2 * fourierCoeff (spinPullback φ (b m)) (-n - 1 : ℤ) := by
      have h2 : (√2 : ℂ) * √2 = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
      rw [hbasis, map_smul, inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm, hflip,
        ← mul_assoc, h2, ← hb, b.repr_apply_apply]
    _ = _ := by
      have hae : spinPullback φ (b m) =ᵐ[AddCircle.haarAddCircle]
          fun x ↦ spinWeight φ x * fourier (m : ℤ) (φ.toCircle x) := by
        rw [← AddCircle.volume_eq_haarAddCircle_one]
        filter_upwards [coeFn_spinPullback φ (b m),
          φ.quasiMeasurePreserving_toCircle.ae (hb' m)] with x h₁ h₂
        rw [h₁, h₂]
      rw [fourierCoeff_congr_ae hae, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, div_one,
        one_smul]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      change fourier (-(-n - 1 : ℤ)) (t : UnitAddCircle) • (spinWeight φ (t : UnitAddCircle) *
        fourier (m : ℤ) ((φ.val t : ℝ) : UnitAddCircle)) = _
      rw [spinWeight_coe, fourier_coe_apply, fourier_coe_apply, smul_eq_mul, mul_assoc (√_ : ℂ),
        ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- **The lifts of the circle diffeomorphisms act on the one-particle vectors** by real-linear
isometries. The action moves the localisation, it depends on the lift only up to a sign, it is a
sign on the vectors localised in a connected open set of fixed points, it is strongly continuous,
and its antilinear part has oscillatory integrals as matrix entries.
Auxiliary to `module: spinor-diffeos.exists`. -/
theorem exists_diffeoLift_representation :
    ∃ R : DiffeoLift →* (lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ (g : circleDiffeoGroup) (φ : DiffeoLift),
        (∀ t, g.val (circleTurnPoint t) = circleTurnPoint (φ.val t)) →
        (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
          R φ x ∈ majoranaSpace (g.val '' S) ↔ x ∈ majoranaSpace S) ∧
        ∀ J : Set (OnePoint ℝ), IsOpen J → IsPreconnected J → (∀ p ∈ J, g.val p = p) →
          ∃ σ : ℤˣ, ∀ x ∈ majoranaSpace J, R φ x = σ • x) ∧
      (∀ (φ ψ : DiffeoLift) (k : ℤ), (∀ t, φ.val t = ψ.val t + k) →
        ∃ σ : ℤˣ, ∀ x, R φ x = σ • R ψ x) ∧
      (∀ {S : Type*} [TopologicalSpace S] (φ : S → DiffeoLift),
        (Continuous fun p : S × ℝ ↦ (φ p.1).val p.2) →
        (Continuous fun p : S × ℝ ↦ deriv (φ p.1).val p.2) → ∀ x, Continuous fun s ↦ R (φ s) x) ∧
      ∀ (φ : DiffeoLift) (n m : ℕ),
        (R φ (ell2Basis ℕ n) + Complex.I • R φ (Complex.I • ell2Basis ℕ n) :
          lp (fun _ : ℕ ↦ ℂ) 2) m =
          2 * ∫ t in (0 : ℝ)..1, (√(deriv φ.val t) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
            ((n + 1 / 2 : ℝ) * t + (m + 1 / 2 : ℝ) * φ.val t)) :=
  ⟨spinRep, fun _ _ hφ ↦ ⟨fun _ _ ↦ spinRep_mem_iff hφ, fun _ ↦ spinRep_trivial hφ⟩,
    fun _ _ _ ↦ spinRep_sign, fun _ ↦ continuous_spinRep, spinRep_antilinear_apply⟩

end CftAnyons
