/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalMobiusNet
import CftAnyons.Defs.CircleNet
import CftAnyons.Defs.UpperExtension
import CftAnyons.ForMathlib.SelfAdjointParts
import CftAnyons.Results.Nets.MobiusGenerators
import CftAnyons.Results.Nets.PositiveTranslations
import CftAnyons.Results.Nets.ReehSchlieder
import CftAnyons.Results.Nets.TwoSidedStrip

/-! # The algebras of arcs are factors

In a local Möbius covariant net whose vacuum is the only invariant vector up to scalars the centre
of the algebra of every arc consists of scalars.

Let `z` be a self-adjoint central element of the algebra of the positive half-line. The translates
of `z` by `a ≥ 0` stay in the algebra and commute with `z`, so `⟪z Ω, U(a) z Ω⟫` is real for every
real `a`. It is the boundary value of a bounded holomorphic function on the upper half-plane, so it
is constant and `z Ω` is fixed by the translations, and in the same way by their conjugates by the
half turn. These generate the Möbius group, so `z Ω` is a multiple of `Ω`, which is separating. -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem mobiusRot_neg_pi_mul : mobiusRot (-Real.pi) * mobiusRot Real.pi = 1 := by
  rw [← mobiusRot_add, neg_add_cancel]
  simpa only [zero_add, mobiusRot_two_pi] using (mobiusRot_periodic 0).symm

/-- The conjugates of the translations by the half turn. -/
private noncomputable def conjTranslate (a : ℝ) : PSL :=
  mobiusRot Real.pi * mobiusTranslate a * mobiusRot (-Real.pi)

private theorem conjTranslate_zero : conjTranslate 0 = 1 := by
  rw [conjTranslate, mobiusTranslate_zero, mul_one]
  exact mul_eq_one_comm.mp mobiusRot_neg_pi_mul

private theorem mobiusTranslate_inv (a : ℝ) : (mobiusTranslate a)⁻¹ = mobiusTranslate (-a) := by
  rw [inv_eq_iff_mul_eq_one, ← mobiusTranslate_add, add_neg_cancel, mobiusTranslate_zero]

private theorem conjTranslate_inv (a : ℝ) : (conjTranslate a)⁻¹ = conjTranslate (-a) := by
  rw [conjTranslate, conjTranslate, eq_inv_of_mul_eq_one_left mobiusRot_neg_pi_mul,
    ← mobiusTranslate_inv]
  group

private theorem mobiusTranslate_smul_le_or (a : ℝ) :
    mobiusTranslate a • ProperArc.positiveHalfLine ≤ ProperArc.positiveHalfLine ∨
      (mobiusTranslate a)⁻¹ • ProperArc.positiveHalfLine ≤ ProperArc.positiveHalfLine := by
  rw [mobiusTranslate_inv]
  exact (le_total 0 a).imp mobiusTranslate_smul_positiveHalfLine_le
    fun h ↦ mobiusTranslate_smul_positiveHalfLine_le (neg_nonneg.mpr h)

private theorem conjTranslate_smul_le_or (a : ℝ) :
    conjTranslate a • ProperArc.positiveHalfLine ≤ ProperArc.positiveHalfLine ∨
      (conjTranslate a)⁻¹ • ProperArc.positiveHalfLine ≤ ProperArc.positiveHalfLine := by
  rw [conjTranslate_inv]
  refine (le_total a 0).imp (fun h ↦ ?_) conj_mobiusTranslate_smul_positiveHalfLine_le
  simpa only [conjTranslate, neg_neg] using
    conj_mobiusTranslate_smul_positiveHalfLine_le (neg_nonneg.mpr h)

/-- A contractive extension stays one after conjugation by a fixed unitary. -/
private theorem hasUpperExtension_conjTranslate (A : LocalMobiusNet H) :
    HasUpperExtension fun a ↦ (A.U (conjTranslate a) : H →L[ℂ] H) := by
  obtain ⟨S, hS, hb, hd⟩ := hasUpperExtension_mobiusTranslate A.stronglyContinuous A.positiveEnergy
  refine ⟨fun z ↦ (A.U (mobiusRot Real.pi) : H →L[ℂ] H) * S z *
    (A.U (mobiusRot (-Real.pi)) : H →L[ℂ] H), fun a ↦ ?_, fun z hz ↦ ?_, fun ξ ↦ ?_⟩
  · simp only [hS, conjTranslate, map_mul, Submonoid.coe_mul]
  · rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact hb z hz
  · exact (A.U (mobiusRot Real.pi) : H →L[ℂ] H).differentiable.comp_diffContOnCl
      (hd ((A.U (mobiusRot (-Real.pi)) : H →L[ℂ] H) ξ))

namespace LocalMobiusNet

variable {A : LocalMobiusNet H} {z : H →L[ℂ] H}

private theorem coe_U_inv (g : PSL) :
    (A.U g⁻¹ : H →L[ℂ] H) = star (A.U g : H →L[ℂ] H) := by
  rw [map_inv]
  exact Unitary.coe_star

private theorem im_inner_eq_zero_of_smul_le {I : ProperArc} (hz : z ∈ A.algebras I)
    (hz' : z ∈ (A.algebras I).commutant) (hs : IsSelfAdjoint z) {g : PSL} (hg : g • I ≤ I) :
    (⟪z A.vacuum, (A.U g : H →L[ℂ] H) (z A.vacuum)⟫_ℂ).im = 0 := by
  have hx := A.algebras.monotone hg ((A.mem_algebras_iff_conj_mem g I z).mp hz)
  have hv : ((A.U g : H →L[ℂ] H) * z * star (A.U g : H →L[ℂ] H)) A.vacuum =
      (A.U g : H →L[ℂ] H) (z A.vacuum) := by
    rw [← coe_U_inv]
    exact congrArg (fun x ↦ (A.U g : H →L[ℂ] H) (z x)) (A.vacuum_invariant g⁻¹)
  rw [← hv]
  exact hs.im_inner_apply_apply_eq_zero (hs.conjugate _)
    (VonNeumannAlgebra.mem_commutant_iff.mp hz' _ hx).symm _

private theorem im_inner_eq_zero {I : ProperArc} (hz : z ∈ A.algebras I)
    (hz' : z ∈ (A.algebras I).commutant) (hs : IsSelfAdjoint z) {g : PSL}
    (hg : g • I ≤ I ∨ g⁻¹ • I ≤ I) :
    (⟪z A.vacuum, (A.U g : H →L[ℂ] H) (z A.vacuum)⟫_ℂ).im = 0 := by
  refine hg.elim (im_inner_eq_zero_of_smul_le hz hz' hs) fun h ↦ ?_
  have := im_inner_eq_zero_of_smul_le hz hz' hs h
  rwa [coe_U_inv, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.conj_im,
    neg_eq_zero] at this

/-- A family of Möbius maps with a contractive extension, each of which or its inverse maps the arc
into itself, fixes the vector of a self-adjoint central element. -/
private theorem apply_eq_of_hasUpperExtension {I : ProperArc} (hz : z ∈ A.algebras I)
    (hz' : z ∈ (A.algebras I).commutant) (hs : IsSelfAdjoint z) {g : ℝ → PSL} (h0 : g 0 = 1)
    (hU : HasUpperExtension fun a ↦ (A.U (g a) : H →L[ℂ] H))
    (hg : ∀ a, g a • I ≤ I ∨ (g a)⁻¹ • I ≤ I) (a : ℝ) :
    (A.U (g a) : H →L[ℂ] H) (z A.vacuum) = z A.vacuum := by
  obtain ⟨S, hS, hb, hd⟩ := hU
  set v := z A.vacuum
  have hf : ⟪v, S a v⟫_ℂ = ⟪v, S (0 : ℝ) v⟫_ℂ := by
    refine eq_of_im_eq_zero_on_real (f := fun ζ ↦ ⟪v, S ζ v⟫_ℂ) (C := ‖v‖ * ‖v‖)
      ((innerSL ℂ v).differentiable.comp_diffContOnCl (hd v)) (fun ζ hζ ↦ ?_) (fun t ↦ ?_) a
      (Complex.ofReal_im a).ge
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((S ζ).le_of_opNorm_le (hb ζ hζ) v |>.trans_eq (one_mul _)) (norm_nonneg v))
    · simp only [hS]
      exact im_inner_eq_zero hz hz' hs (hg t)
  simp only [hS, h0, map_one, OneMemClass.coe_one, one_apply_eq_self] at hf
  have hn : ‖(A.U (g a) : H →L[ℂ] H) v‖ = ‖v‖ := Unitary.norm_map (A.U (g a)) v
  refine (eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) hn.ge ?_).symm
  rw [hf, hn, inner_self_eq_norm_sq]

/-- A self-adjoint central element of the algebra of the positive half-line is a scalar. -/
private theorem HasUniqueVacuum.exists_eq_smul_one_of_isSelfAdjoint (hA : A.HasUniqueVacuum)
    (hz : z ∈ A.algebras ProperArc.positiveHalfLine)
    (hz' : z ∈ (A.algebras ProperArc.positiveHalfLine).commutant) (hs : IsSelfAdjoint z) :
    ∃ c : ℂ, z = c • 1 := by
  let G : Subgroup PSL :=
    { carrier := {g | (A.U g : H →L[ℂ] H) (z A.vacuum) = z A.vacuum}
      one_mem' := by simp
      mul_mem' {g h} hg hh := by
        change (A.U (g * h) : H →L[ℂ] H) (z A.vacuum) = _
        rw [map_mul]
        exact (congrArg (A.U g : H →L[ℂ] H) hh).trans hg
      inv_mem' {g} hg := by
        change (A.U g⁻¹ : H →L[ℂ] H) (z A.vacuum) = _
        have h : (A.U g⁻¹ : H →L[ℂ] H) ((A.U g : H →L[ℂ] H) (z A.vacuum)) = z A.vacuum := by
          rw [coe_U_inv]
          exact congr($(Unitary.coe_star_mul_self (A.U g)) (z A.vacuum))
        rwa [show (A.U g : H →L[ℂ] H) (z A.vacuum) = z A.vacuum from hg] at h }
  have hG : G = ⊤ := subgroup_eq_top_of_mobiusTranslate_mem
    (apply_eq_of_hasUpperExtension hz hz' hs mobiusTranslate_zero
      (hasUpperExtension_mobiusTranslate A.stronglyContinuous A.positiveEnergy)
      mobiusTranslate_smul_le_or)
    (apply_eq_of_hasUpperExtension hz hz' hs conjTranslate_zero
      (hasUpperExtension_conjTranslate A) conjTranslate_smul_le_or)
  obtain ⟨c, hc⟩ := hA (z A.vacuum) fun g ↦ (hG ▸ Subgroup.mem_top g : g ∈ G)
  refine ⟨c, sub_eq_zero.mp ((A.hasCyclicSeparatingVacuum ProperArc.positiveHalfLine).2 _ ?_ ?_)⟩
  · exact sub_mem hz ((A.algebras ProperArc.positiveHalfLine).toStarSubalgebra.smul_mem
      (one_mem _) c)
  · change z A.vacuum - c • A.vacuum = 0
    rw [hc, sub_self]

end LocalMobiusNet

/-- A central element of the algebra of the positive half-line is a scalar. -/
private theorem LocalMobiusNet.HasUniqueVacuum.exists_eq_smul_one_positiveHalfLine
    {A : LocalMobiusNet H} (hA : A.HasUniqueVacuum) {z : H →L[ℂ] H}
    (hz : z ∈ A.algebras ProperArc.positiveHalfLine)
    (hz' : z ∈ (A.algebras ProperArc.positiveHalfLine).commutant) : ∃ c : ℂ, z = c • 1 := by
  obtain ⟨b, hb, c, hc, hsb, hsc, rfl⟩ := VonNeumannAlgebra.exists_eq_add_I_smul hz
  have hsmul (w : ℂ) {x : H →L[ℂ] H}
      (hx : x ∈ (A.algebras ProperArc.positiveHalfLine).commutant) :
      w • x ∈ (A.algebras ProperArc.positiveHalfLine).commutant :=
    (A.algebras ProperArc.positiveHalfLine).commutant.toStarSubalgebra.smul_mem hx w
  have hstar : star (b + Complex.I • c) = b - Complex.I • c := by
    rw [star_add, star_smul, hsb.star_eq, hsc.star_eq, Complex.star_def, Complex.conj_I, neg_smul,
      sub_eq_add_neg]
  have hz'' := star_mem hz'
  rw [hstar] at hz''
  have hb' : b ∈ (A.algebras ProperArc.positiveHalfLine).commutant := by
    convert hsmul (1 / 2) (add_mem hz' hz'') using 1
    module
  have hc' : c ∈ (A.algebras ProperArc.positiveHalfLine).commutant := by
    convert hsmul (-Complex.I) (sub_mem hz' hb') using 1
    rw [add_sub_cancel_left, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  obtain ⟨p, rfl⟩ := hA.exists_eq_smul_one_of_isSelfAdjoint hb hb' hsb
  obtain ⟨q, rfl⟩ := hA.exists_eq_smul_one_of_isSelfAdjoint hc hc' hsc
  exact ⟨p + Complex.I * q, by rw [add_smul, mul_smul]⟩

/-- If the vacuum is the only invariant vector up to scalars, then the algebras of the arcs are
factors. `module: arc-algebra-factor.main` -/
theorem LocalMobiusNet.HasUniqueVacuum.exists_eq_smul_one {A : LocalMobiusNet H}
    (hA : A.HasUniqueVacuum) (I : ProperArc) {z : H →L[ℂ] H} (hz : z ∈ A.algebras I)
    (hz' : z ∈ (A.algebras I).commutant) : ∃ c : ℂ, z = c • 1 := by
  obtain ⟨g, rfl⟩ := exists_mobius_smul_positiveHalfLine I
  rw [← SetLike.mem_coe, ← A.covariance] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have hu : star (A.U g : H →L[ℂ] H) * (A.U g : H →L[ℂ] H) = 1 := Unitary.coe_star_mul_self (A.U g)
  have hu' : (A.U g : H →L[ℂ] H) * star (A.U g : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self (A.U g)
  simp only [LocalMobiusNet.coe_U_inv] at hz' ⊢
  obtain ⟨c, rfl⟩ := hA.exists_eq_smul_one_positiveHalfLine hy
    (VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb ↦ by
      have h := VonNeumannAlgebra.mem_commutant_iff.mp hz' _
        ((A.mem_algebras_iff_conj_mem g _ b).mp hb)
      have key (p q : H →L[ℂ] H) : star (A.U g : H →L[ℂ] H) *
          ((A.U g : H →L[ℂ] H) * p * star (A.U g : H →L[ℂ] H) *
            ((A.U g : H →L[ℂ] H) * q * star (A.U g : H →L[ℂ] H))) * (A.U g : H →L[ℂ] H) =
          p * q := calc
        _ = (star (A.U g : H →L[ℂ] H) * (A.U g : H →L[ℂ] H)) * p *
            (star (A.U g : H →L[ℂ] H) * (A.U g : H →L[ℂ] H)) * q *
            (star (A.U g : H →L[ℂ] H) * (A.U g : H →L[ℂ] H)) := by simp only [mul_assoc]
        _ = p * q := by rw [hu, one_mul, mul_one, mul_one]
      rw [← key b y, h, key])
  exact ⟨c, by rw [mul_smul_comm, mul_one, smul_mul_assoc, hu']⟩

end CftAnyons
