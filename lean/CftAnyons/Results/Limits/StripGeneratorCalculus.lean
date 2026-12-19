/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.GeneratorPower
public import CftAnyons.Defs.SmoothDomain
public import CftAnyons.Results.Limits.StripGeneratorCalculus.Difference

/-! # The generator of a strip through bounded functions -/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace CftAnyons

open StripGeneratorCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem stripUnitary_properties (X : H →L[ℂ] H)
    (hX : IsSelfAdjoint X) (hi : Function.Injective X) :
    (∀ t, stripUnitary X t ∘L X =
      cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X ∧
      (∀ V : H →L[ℂ] H, V ∘L X =
        cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X →
          V = stripUnitary X t) ∧ stripUnitary X t ∈ unitary (H →L[ℂ] H)) ∧
    ∀ s t, stripUnitary X (s + t) = stripUnitary X s * stripUnitary X t := by
  let g := fun (t : ℝ) (z : ℂ) ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)
  let Y := fun t ↦ cfc (g t) X
  have hn := hX.isStarNormal
  have hg (t : ℝ) : ContinuousOn (g t) (spectrum ℂ X) :=
    (continuous_stripUnitary_symbol t).continuousOn
  have hcomp (t : ℝ) : stripUnitary X t * X = Y t :=
    stripUnitary_comp X t (exists_stripUnitary X t)
  have hcanc {V W : H →L[ℂ] H} (he : V * X = W * X) : V = W := by
    have hd := hX.denseRange_of_injective hi
    apply DFunLike.ext'
    apply Continuous.ext_on hd V.continuous W.continuous
    rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun he v
  have hcomm (t : ℝ) : Commute X (Y t) := by
    simpa only [cfc_id' (R := ℂ) (ha := hn)] using
      (cfc_commute_cfc (fun z : ℂ ↦ z) (g t) X)
  have hzero : stripUnitary X 0 = 1 := by
    apply hcanc
    rw [hcomp, one_mul]
    simpa [Y, g] using (cfc_id' (R := ℂ) (a := X) (ha := hn))
  have hadd (s t : ℝ) : stripUnitary X (s + t) = stripUnitary X s * stripUnitary X t := by
    apply hcanc
    apply hcanc
    calc
      stripUnitary X (s + t) * X * X = Y (s + t) * X := by rw [hcomp]
      _ = Y s * Y t := by
        dsimp only [Y]
        have he : cfc (g (s + t)) X * X = cfc (g (s + t)) X * cfc (id : ℂ → ℂ) X :=
          congrArg (cfc (g (s + t)) X * ·) (cfc_id ℂ X hn).symm
        rw [he, ← cfc_mul _ _ _ (hg _) (continuous_id.continuousOn),
          ← cfc_mul _ _ _ (hg _) (hg _)]
        apply cfc_congr
        intro z _
        dsimp [g]
        rw [show -(((s + t : ℝ) : ℂ) * (Real.log ‖z‖ : ℂ)) * Complex.I =
          -((s : ℂ) * (Real.log ‖z‖ : ℂ)) * Complex.I +
            -((t : ℂ) * (Real.log ‖z‖ : ℂ)) * Complex.I by push_cast; ring, Complex.exp_add]
        ring
      _ = stripUnitary X s * X * Y t := by rw [hcomp]
      _ = stripUnitary X s * (Y t * X) := by rw [mul_assoc, (hcomm t).eq]
      _ = stripUnitary X s * stripUnitary X t * X * X := by rw [← hcomp, ← mul_assoc, ← mul_assoc]
  refine ⟨fun t ↦ ⟨hcomp t, fun V hV ↦ hcanc (hV.trans (hcomp t).symm), ?_⟩, hadd⟩
  have hu : IsUnit (stripUnitary X t) := isUnit_iff_exists.mpr ⟨stripUnitary X (-t),
    by rw [← hadd, add_neg_cancel, hzero], by rw [← hadd, neg_add_cancel, hzero]⟩
  apply hu.mem_unitary_of_star_mul_self
  apply hcanc
  have hid : star (Y t) * Y t = star X * X := star_mul_stripUnitary_symbol hn t
  rw [← hcomp, star_mul, mul_assoc, ← mul_assoc (star (stripUnitary X t))] at hid
  ext v
  have hev := DFunLike.congr_fun hid v
  rw [hX.star_eq] at hev
  exact hi hev

/-- The log-resolvent and strip generator are positive, the generator is densely defined and
self-adjoint, and the strip unitaries form a group. `module: strip-generator-calculus.basic` -/
theorem stripGenerator_isSelfAdjoint (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) :
    Function.Injective (logResolvent X) ∧ 0 ≤ logResolvent X ∧ logResolvent X ≤ 1 ∧
    Dense ((stripGenerator X).domain : Set H) ∧ IsSelfAdjoint (stripGenerator X) ∧
    (stripGenerator X).IsClosed ∧
    (∀ x : (stripGenerator X).domain, 0 ≤ (⟪(x : H), stripGenerator X x⟫_ℂ).re) ∧
    (∀ t, stripUnitary X t ∘L X =
      cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X ∧
      (∀ V : H →L[ℂ] H, V ∘L X =
        cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X →
          V = stripUnitary X t) ∧ stripUnitary X t ∈ unitary (H →L[ℂ] H)) ∧
    ∀ s t, stripUnitary X (s + t) = stripUnitary X s * stripUnitary X t := by
  obtain ⟨hi, hR0, hR1⟩ := resolvent_properties h0 h1 hinj
  have ha := generator_selfAdjoint h0 h1 hinj
  refine ⟨hi, hR0, hR1, ha.dense_domain, ha, ha.isClosed, ?_,
    stripUnitary_properties X (IsSelfAdjoint.of_nonneg h0) hinj⟩
  rintro ⟨x, hx⟩
  obtain ⟨v, rfl⟩ := mem_stripGenerator_domain.mp hx
  rw [stripGenerator_apply hi]
  have hs : IsSelfAdjoint (logResolvent X) := IsSelfAdjoint.of_nonneg hR0
  have he : ⟪logResolvent X v, v - logResolvent X v⟫_ℂ =
      ⟪v, logResolvent X (v - logResolvent X v)⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs) _ _
  change 0 ≤ (⟪logResolvent X v, v - logResolvent X v⟫_ℂ).re
  rw [he]
  have hp : 0 ≤ logResolvent X * (1 - logResolvent X) := by
    have hcomm : Commute (logResolvent X) (1 - logResolvent X) :=
      (Commute.one_right _).sub_right (Commute.refl _)
    exact Commute.mul_nonneg hR0 (sub_nonneg.mpr hR1) hcomm
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hp).re_inner_nonneg_right v

private theorem injective_rpow {X : H →L[ℂ] H} (h0 : 0 ≤ X) (hi : Function.Injective X)
    {τ : ℝ} (hτ : 0 < τ) : Function.Injective (⇑(X ^ τ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt τ
  have hnτ : 0 < (n : ℝ) - τ := sub_pos.mpr hn
  have he : X ^ n = X ^ ((n : ℝ) - τ) * X ^ τ := by
    rw [← CFC.rpow_natCast X n h0, CFC.rpow_eq_cfc_real (y := (n : ℝ)) h0,
      CFC.rpow_eq_cfc_real (y := (n : ℝ) - τ) h0, CFC.rpow_eq_cfc_real (y := τ) h0,
      ← cfc_mul _ _ X (Real.continuous_rpow_const hnτ.le).continuousOn
        (Real.continuous_rpow_const hτ.le).continuousOn]
    apply cfc_congr
    intro u hu
    have hu0 : 0 ≤ u := (algebraMap_le_iff_le_spectrum
      (ha := IsSelfAdjoint.of_nonneg h0)).mp (by simpa using h0) u hu
    change u ^ (n : ℝ) = u ^ ((n : ℝ) - τ) * u ^ τ
    rw [← Real.rpow_add' hu0 (by linarith : (n : ℝ) - τ + τ ≠ 0), sub_add_cancel]
  have hpow (m : ℕ) : Function.Injective (⇑(X ^ m)) := by
    induction m with
    | zero =>
      rw [pow_zero]
      intro x y he
      simpa only [one_apply_eq_self] using he
    | succ m ih =>
      rw [pow_succ]
      exact ih.comp hi
  intro x y hxy
  apply hpow n
  rw [he]
  change (X ^ ((n : ℝ) - τ)) ((X ^ τ) x) = (X ^ ((n : ℝ) - τ)) ((X ^ τ) y)
  rw [hxy]

/-- Heat-regularized vectors lie in every power domain and form a core for each power.
`module: strip-generator-calculus.powers` -/
theorem powerDomain_core (X : H →L[ℂ] H) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (s : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    LinearMap.range (X ^ τ).toLinearMap ≤ smoothDomain X ∧
    (∀ v, ((X ^ τ) v, cfc (fun x : ℝ ↦ if x = 0 then 0 else (1 - Real.log x) ^ s * x ^ τ) X v)
      ∈ (generatorPower X s).graph) ∧
    (∀ w, ∀ ε > 0, ∃ v v', (X ^ τ) v = (logResolvent X ^ s) v' ∧ ‖v' - w‖ < ε) ∧
    (∀ x, x ∈ powerDomain X (s + 1) ↔ ∃ hx : x ∈ (stripGenerator X).domain,
      x + stripGenerator X ⟨x, hx⟩ ∈ powerDomain X s) ∧
    (∀ x y, (x, y) ∈ (generatorPower X s).graph →
      (∀ σ : ℝ, 0 < σ → ((X ^ σ) x, (X ^ σ) y) ∈ (generatorPower X s).graph) ∧
      Tendsto (fun σ : ℝ ↦ (X ^ σ) y) (𝓝[>] 0) (𝓝 y)) ∧
    ∀ x y z, (x, y) ∈ (generatorPower X s).graph →
      (x, z) ∈ (generatorPower X (s + 1)).graph → ‖y‖ ≤ ‖z‖ := by
  obtain ⟨hi, hR0, hR1⟩ := resolvent_properties h0 h1 hinj
  let R := logResolvent X
  let F := fun m : ℕ ↦ cfc (fun x : ℝ ↦ if x = 0 then 0 else (1 - Real.log x) ^ m * x ^ τ) X
  have he (m : ℕ) : X ^ τ = R ^ m * F m := rpow_eq_resolvent_pow_mul h0 h1 m hτ
  have happ (m : ℕ) (v : H) : (X ^ τ) v = (R ^ m) (F m v) := DFunLike.congr_fun (he m) v
  have hg (m : ℕ) {x y : H} :
      (x, y) ∈ (generatorPower X m).graph ↔ (R ^ m) y = x := by
    rw [generatorPower_graph hi]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨hleft, rfl⟩ := Prod.mk.inj hv
      exact hleft
    · intro h
      exact ⟨y, Prod.ext h rfl⟩
  refine ⟨?_, fun v ↦ (hg s).mpr (happ s v).symm, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact mem_smoothDomain.mpr fun m ↦ mem_powerDomain.mpr ⟨F m v, (happ m v).symm⟩
  · intro w ε hε
    have hFi : Function.Injective (F s) := fun x y hxy ↦
      injective_rpow h0 hinj hτ ((happ s x).trans ((congrArg (⇑(R ^ s)) hxy).trans
        (happ s y).symm))
    have hFd : DenseRange (F s) := IsSelfAdjoint.denseRange_of_injective IsSelfAdjoint.cfc hFi
    obtain ⟨v, hv⟩ := Metric.denseRange_iff.mp hFd w ε hε
    exact ⟨v, F s v, happ s v, by simpa [dist_eq_norm, norm_sub_rev] using hv⟩
  · intro x
    rw [powerDomain_succ, Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hx : R v ∈ (stripGenerator X).domain := mem_stripGenerator_domain.mpr ⟨v, rfl⟩
      refine ⟨hx, ?_⟩
      change R v + stripGenerator X ⟨R v, hx⟩ ∈ powerDomain X s
      rwa [stripGenerator_apply hi, add_sub_cancel]
    · rintro ⟨hx, hv⟩
      exact ⟨x + stripGenerator X ⟨x, hx⟩, hv,
        (mem_stripGraph_iff hi).mp ((stripGenerator X).mem_graph ⟨x, hx⟩)⟩
  · intro x y hxy
    refine ⟨fun σ _ ↦ (hg s).mpr ?_, tendsto_rpow_apply h0 h1 hinj y⟩
    have hc : Commute R (X ^ σ) := by
      rw [CFC.rpow_eq_cfc_real h0, show R = logResolvent X from rfl, logResolvent]
      exact cfc_commute_cfc _ _ X
    exact (DFunLike.congr_fun (hc.pow_left s).eq y).trans
      (congrArg (⇑(X ^ σ)) ((hg s).mp hxy))
  · intro x y z hy hz
    have hz' : (R ^ s) (R z) = x := by
      simpa only [pow_succ, mul_apply_eq_comp] using (hg (s + 1)).mp hz
    have hEq : y = R z := (generatorPower X s).mem_graph_snd_inj hy ((hg s).mpr hz') rfl
    rw [hEq]
    have hRn := (CStarAlgebra.norm_le_one_iff_of_nonneg R hR0).mpr hR1
    simpa only [one_mul] using R.le_of_opNorm_le hRn z

end CftAnyons
