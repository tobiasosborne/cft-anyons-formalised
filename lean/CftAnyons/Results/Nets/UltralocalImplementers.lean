/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.UltralocalNet
import CftAnyons.Results.Nets.ArcProjectionRules
import CftAnyons.Results.Nets.DiffeoUnitaries
import CftAnyons.Results.Nets.ExponentialAlgebraRules
import CftAnyons.Results.Nets.ExponentialVectors

/-!
# Local implementers of the ultralocal net

The unitaries of the diffeomorphisms of the circle on `L²(ℝ/ℤ)` act on the exponential vectors. The
resulting unitaries implement the diffeomorphisms on the ultralocal net, locally and without phases.
The net is not a conformal field theory.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If a unitary `u` fixes the range of a projection `P` pointwise, its second quantisation `V` lies
in the exponential algebra of `1 - P`. -/
private theorem IsExponential.mem_expAlgebra_one_sub {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {e : K → H} (he : IsExponential e) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) {u : unitary (K →L[ℂ] K)} {V : unitary (H →L[ℂ] H)}
    (hV : ∀ f, (V : H →L[ℂ] H) (e f) = e ((u : K →L[ℂ] K) f)) (hu : (u : K →L[ℂ] K) * P = P) :
    (V : H →L[ℂ] H) ∈ expAlgebra e (1 - P) := by
  have hu' : P * (u : K →L[ℂ] K) = P := by
    have h : star (u : K →L[ℂ] K) * P = P := by
      conv_lhs => rw [← hu, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    simpa [hP.isSelfAdjoint.star_eq] using congr(star $h)
  have huP (f : K) : (u : K →L[ℂ] K) (P f) = P f := congr($hu f)
  have hPu (f : K) : P ((u : K →L[ℂ] K) f) = P f := congr($hu' f)
  rw [← he.commutant_expAlgebra hP, VonNeumannAlgebra.mem_commutant_iff]
  refine fun T hT ↦ ((StarSubalgebra.mem_centralizer_iff ℂ).mp hT V ?_).1.symm
  refine (StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_
  rintro T ⟨f, k, hf, hk, hT⟩
  have hc : Commute T (V : H →L[ℂ] H) := by
    refine ContinuousLinearMap.ext_on he.dense_span ?_
    rintro _ ⟨h, rfl⟩
    have hkh : ⟪k, (u : K →L[ℂ] K) h⟫_ℂ = ⟪k, h⟫_ℂ := by
      rw [← hk, hP.isSelfAdjoint.isSymmetric.apply_clm, hPu,
        ← hP.isSelfAdjoint.isSymmetric.apply_clm]
    have huf : (u : K →L[ℂ] K) f = f := by rw [← hf, huP]
    simp [hV, hT, hkh, hPu, huf, huP]
  refine ⟨hc, ?_⟩
  have h : Commute (star (V : H →L[ℂ] H)) T := by
    calc star (V : H →L[ℂ] H) * T
        = star (V : H →L[ℂ] H) * (T * V) * star (V : H →L[ℂ] H) := by
          rw [mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem V.2, mul_one]
      _ = T * star (V : H →L[ℂ] H) := by
          rw [hc.eq, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  simpa using congr(star $(h.eq))

/-- The ultralocal net has projectively continuous local implementers of the diffeomorphisms of the
circle. They are the second quantisations of unitaries of `L²(ℝ/ℤ)`, and no phase occurs.
`module: ultralocal-implementers.exists` -/
theorem IsUltralocalNet.exists_localImplementers {e : TurnL2 → H} {A : CircleNet H}
    (h : IsUltralocalNet e A) : ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
      LocalImplementers A circleDiffeoGroup U ∧ IsProjectivelyContinuous U := by
  obtain ⟨u, hu, hloc, hcont⟩ := exists_unitary_circleDiffeo
  obtain ⟨Γ, hΓ, hΓc⟩ := h.isExponential.exists_unitary
  refine ⟨fun g ↦ Γ (u g), ⟨fun g I ↦ ?_, fun g I hg ↦ ?_, fun g g' ↦ ⟨1, norm_one, ?_⟩⟩, ?_⟩
  · rw [h.algebras_eq, h.algebras_eq, image_expAlgebra _ (u g) _ (hΓ _), hu]
  · have hm := h.isExponential.mem_expAlgebra_one_sub (isStarProjection_arcProjection I.compl)
      (hΓ (u g)) (hloc g I hg)
    rwa [arcProjection_compl, sub_sub_cancel, ← h.algebras_eq] at hm
  · have hm : Γ (u g) * Γ (u g') = Γ (u (g * g')) :=
      (Γ.map_mul _ _).symm.trans (congrArg Γ (u.map_mul g g').symm)
    exact (congrArg Subtype.val hm).trans (one_smul ℂ _).symm
  · intro n S F k hF hk ξ η
    exact (continuous_const.inner (hΓc _ (hcont n S F k hF hk) ξ)).norm

end CftAnyons
