/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalInteraction
public import CftAnyons.Defs.SmearedProbe
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Integral.Average
import CftAnyons.Defs.StripUnitaryExponential
import CftAnyons.ForMathlib.UnitaryExponential
import CftAnyons.Results.Limits.SmearedProbe
import CftAnyons.Results.Limits.StripGeneratorCalculus
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Convex.Integral

/-! # The dynamics of the heats of a local interaction, and its time averages

The time translates under the heat `exp (-θ (H - e))` of a finite system are the evolution with `H`,
with the time in units of `θ`. The smearing against the normalised indicator function of `[-s, s]`
is the time average. The average of the evolution with the terms in `U` lies in the algebra of `U`,
and it is as close to the smearing as the two evolutions are for the times of the average.
-/

@[expose] public section

open MeasureTheory Set
open NormedSpace (exp)

namespace CftAnyons

section Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The time translation under an injective positive contraction is an automorphism of the bounded
operators. Auxiliary to `module: lattice-limit-net.propagation`. -/
theorem exists_mulEquiv_eq_timeTranslate {X : E →L[ℂ] E} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (t : ℝ) :
    ∃ c : (E →L[ℂ] E) ≃* (E →L[ℂ] E), ∀ A, c A = timeTranslate X t A := by
  obtain ⟨-, -, -, -, -, -, -, hmem, hadd⟩ := stripGenerator_isSelfAdjoint X h0 h1 hinj
  let u (s : ℝ) : unitary (E →L[ℂ] E) := ⟨stripUnitary X s, (hmem s).2.2⟩
  have hu (s s' : ℝ) : u (s + s') = u s * u s' := Subtype.ext (hadd s s')
  have h : u (-t) = (u t)⁻¹ := eq_inv_of_mul_eq_one_left <| by
    rw [← hu, neg_add_cancel, ← mul_eq_left (a := u 0), ← hu, add_zero]
  refine ⟨(Unitary.conjStarAlgAut ℂ (E →L[ℂ] E) (u t) : (E →L[ℂ] E) ≃⋆ₐ[ℂ] (E →L[ℂ] E)),
    fun A ↦ ?_⟩
  have h' : stripUnitary X (-t) = star (stripUnitary X t) := congrArg Subtype.val h
  rw [timeTranslate, h', ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← mul_assoc]
  rfl

/-- The time translates under the heat `exp (-θ (H - e))` are the conjugations with `exp (i θ s H)`.
Auxiliary to `module: lattice-limit-net.propagation`. -/
theorem timeTranslate_exp_neg_smul [FiniteDimensional ℂ E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {θ e : ℝ} (h0 : 0 ≤ exp (-θ • (H - (e : ℂ) • (1 : E →L[ℂ] E)))) (s : ℝ) (A : E →L[ℂ] E) :
    timeTranslate (exp (-θ • (H - (e : ℂ) • (1 : E →L[ℂ] E)))) s A =
      exp ((((θ * s : ℝ) : ℂ) * Complex.I) • H) * A *
        exp ((((-(θ * s) : ℝ) : ℂ) * Complex.I) • H) := by
  have hX : -θ • (H - (e : ℂ) • (1 : E →L[ℂ] E)) =
      -((θ : ℂ) • H + ((-(θ * e) : ℝ) : ℂ) • (1 : E →L[ℂ] E)) := by
    rw [← Complex.coe_smul]
    push_cast
    module
  have hθ : IsSelfAdjoint ((θ : ℂ) • H) := IsSelfAdjoint.smul (Complex.conj_ofReal θ) hH
  have hU (u : ℝ) : ((u : ℂ) * Complex.I) • (θ : ℂ) • H =
      (((θ * u : ℝ) : ℂ) * Complex.I) • H := by
    rw [smul_smul]
    push_cast
    ring_nf
  have hc : Complex.exp (Complex.I * (s * -(θ * e) : ℝ)) *
      Complex.exp (Complex.I * (-s * -(θ * e) : ℝ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [hX] at h0 ⊢
  rw [timeTranslate, stripUnitary_exp_neg_add _ hθ _ h0, stripUnitary_exp_neg_add _ hθ _ h0, hU, hU,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, mul_smul_comm, smul_mul_smul_comm,
    hc, one_smul, mul_neg, mul_assoc]

/-- The smearing against the normalised indicator function of `[-s, s]` is the time average.
Auxiliary to `module: lattice-limit-net.collar`. -/
theorem smearedProbe_eq_average {X : E →L[ℂ] E} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (B : E →L[ℂ] E) (hc : Continuous fun t ↦ timeTranslate X t B)
    {s : ℝ} (hs : 0 < s) :
    smearedProbe X B ((Icc (-s) s).indicator fun _ ↦ ((2 * s)⁻¹ : ℂ)) =
      ⨍ t in Icc (-s) s, timeTranslate X t B := by
  have hf : Integrable ((Icc (-s) s).indicator fun _ ↦ ((2 * s)⁻¹ : ℂ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hs' : volume.real (Icc (-s) s) = 2 * s := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  ext ξ
  rw [(smearedProbe_apply X h0 h1 hinj B _ hf).2.1, setAverage_eq, hs', smul_apply,
    ContinuousLinearMap.integral_apply hc.continuousOn.integrableOn_Icc, ← integral_smul,
    ← integral_indicator measurableSet_Icc]
  congr 1 with t
  by_cases ht : t ∈ Icc (-s) s
  · simp only [indicator_of_mem ht]
    rw [← Complex.coe_smul]
    push_cast
    rfl
  · simp [indicator_of_notMem ht]

end Heat

namespace LocalInteraction

variable {X K T : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Fintype T]

/-- The evolution commutes with scalars. Auxiliary to `module: lattice-limit-net.propagation`. -/
theorem evolution_smul (Φ : LocalInteraction X K T) (U : Set X) (t : ℝ) (c : ℂ) (A : K →L[ℂ] K) :
    Φ.evolution U t (c • A) = c • Φ.evolution U t A := by
  simp only [evolution, mul_smul_comm, smul_mul_assoc]

/-- The evolution is norm continuous in the time.
Auxiliary to `module: lattice-limit-net.collar`. -/
theorem continuous_evolution (Φ : LocalInteraction X K T) (U : Set X) (A : K →L[ℂ] K) :
    Continuous fun t ↦ Φ.evolution U t A :=
  ((NormedSpace.continuous_exp_I_smul _).mul continuous_const).mul
    ((NormedSpace.continuous_exp_I_smul _).comp continuous_neg)

variable [FiniteDimensional ℂ K]

/-- The time average of the evolution with the terms in `U` of a contraction in the algebra of `U`
is a contraction in this algebra. Auxiliary to `module: lattice-limit-net.collar`. -/
theorem average_evolution_mem (Φ : LocalInteraction X K T) {U : Set X} {A : K →L[ℂ] K}
    (hA : A ∈ Φ.alg U) (hA1 : ‖A‖ ≤ 1) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (⨍ u in Icc (-s) s, Φ.evolution U (θ * u) A) ∈ Φ.alg U ∧
      ‖⨍ u in Icc (-s) s, Φ.evolution U (θ * u) A‖ ≤ 1 := by
  have hs0 : volume (Icc (-s) s) ≠ 0 := by simp [hs]
  have hi : IntegrableOn (fun u ↦ Φ.evolution U (θ * u) A) (Icc (-s) s) :=
    ((Φ.continuous_evolution U A).comp (continuous_const_mul θ)).continuousOn.integrableOn_Icc
  let V : Submodule ℝ (K →L[ℂ] K) :=
    (Subalgebra.toSubmodule (Φ.alg U).toSubalgebra).restrictScalars ℝ
  have hV : IsClosed (V : Set (K →L[ℂ] K)) :=
    (Subalgebra.toSubmodule (Φ.alg U).toSubalgebra).isClosed_of_finiteDimensional
  refine ⟨V.convex.set_average_mem hV hs0 (by simp) (.of_forall fun u ↦ Φ.evolution_mem U _ hA) hi,
    mem_closedBall_zero_iff.1 ((convex_closedBall 0 1).set_average_mem Metric.isClosed_closedBall
      hs0 (by simp) (.of_forall fun u ↦ mem_closedBall_zero_iff.2 ?_) hi)⟩
  rwa [Φ.norm_evolution]

/-- The smearing over `[-s, s]` with the heat of a local interaction is as close to the average of
the evolution with the terms in `U` as the two evolutions are at the times of the average.
Auxiliary to `module: lattice-limit-net.collar`. -/
theorem norm_smearedProbe_sub_average_le (Φ : LocalInteraction X K T) {Y : K →L[ℂ] K} (h0 : 0 ≤ Y)
    (h1 : Y ≤ 1) (hinj : Function.Injective Y) {θ e : ℝ} (hθ : 0 < θ)
    (hY : Y = exp (-θ • (Φ.hamiltonian univ - (e : ℂ) • (1 : K →L[ℂ] K)))) {U : Set X}
    {A : K →L[ℂ] K} {s ε : ℝ} (hs : 0 < s)
    (h : ∀ t : ℝ, |t| ≤ θ * s → ‖Φ.evolution univ t A - Φ.evolution U t A‖ ≤ ε) :
    ‖smearedProbe Y A ((Icc (-s) s).indicator fun _ ↦ ((2 * s)⁻¹ : ℂ)) -
      ⨍ u in Icc (-s) s, Φ.evolution U (θ * u) A‖ ≤ ε := by
  have hc (W : Set X) : Continuous fun u ↦ Φ.evolution W (θ * u) A :=
    (Φ.continuous_evolution W A).comp (continuous_const_mul θ)
  have hτ (u : ℝ) : timeTranslate Y u A = Φ.evolution univ (θ * u) A := by
    rw [hY] at h0 ⊢
    exact timeTranslate_exp_neg_smul (Φ.isSelfAdjoint_hamiltonian univ) h0 u A
  rw [smearedProbe_eq_average h0 h1 hinj A (by simpa only [hτ] using hc univ) hs]
  simp only [hτ]
  rw [setAverage_eq, setAverage_eq, ← smul_sub, ← integral_sub (hc _).continuousOn.integrableOn_Icc
    (hc _).continuousOn.integrableOn_Icc, ← setAverage_eq, ← mem_closedBall_zero_iff]
  refine (convex_closedBall 0 ε).set_average_mem Metric.isClosed_closedBall (by simp [hs]) (by simp)
    ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu ↦ mem_closedBall_zero_iff.2
      (h _ ?_))) ((hc _).sub (hc _)).continuousOn.integrableOn_Icc
  rw [abs_mul, abs_of_pos hθ]
  gcongr
  exact abs_le.2 hu

end LocalInteraction

end CftAnyons
