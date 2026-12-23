/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CayleyDisc
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.RamondAction
import CftAnyons.Defs.FermionModes
import CftAnyons.Defs.FockModes
import CftAnyons.ForMathlib.OneSubCpowSeries
import CftAnyons.Results.Fermion.FermionVirasoro
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Nets.RamondVacuumOrbit.CircleAction
import CftAnyons.Results.Nets.RamondVacuumOrbit.CircleField
import CftAnyons.Results.Nets.RamondVacuumOrbit.Descendants
import CftAnyons.Results.Nets.RamondVacuumOrbit.Modes
import CftAnyons.Results.Nets.RamondVacuumOrbit.OrbitSeries

/-!
# The vectors into which the Möbius maps move the vacuum of the periodic fermion

The vectors `Φ w = ∑ w ^ n L₋₁ ^ n Ω / n!` of the open unit disc have the inner products
`(1 - conj w z) ^ (-1 / 8)`, and `Φ (g · 0)` is annihilated by the annihilation part of the field
moved by `g`. The exponent is `-2 / 16`, where `1 / 16` is the eigenvalue of `L₀` at the vacuum.

## Main results

* `CftAnyons.IsFockRep.exists_ramond_orbit`: the map `Φ`.
-/

public section

open Metric
open scoped ComplexConjugate

namespace CftAnyons

open mobiusCover

local notation "𝕋" => AddCircle (1 : ℝ)
local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-- The function `ζ ^ n (1 - w / ζ) ^ (n - 1 / 2)` is `(1 - w / ζ) ^ (-1 / 2) (ζ - w) ^ n`. -/
private theorem mul_sub_pow_apply {w : ℂ} (hw : ‖w‖ < 1) {e₀ : C(𝕋, ℂ)}
    (he₀ : ∀ t, e₀ t = (1 - w * fourier (-1) t) ^ (-1 / 2 : ℂ)) (n : ℕ) (t : 𝕋) :
    (e₀ * (fourier 1 - ContinuousMap.const 𝕋 w) ^ n : C(𝕋, ℂ)) t =
      fourier n t * (1 - w * fourier (-1) t) ^ (n - 1 / 2 : ℂ) := by
  have hz : (fourier 1 t : ℂ) * fourier (-1) t = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  have hne : 1 - w * (fourier (-1) t : ℂ) ≠ 0 := fun h ↦ by
    have h₁ : ‖w * (fourier (-1) t : ℂ)‖ = ‖w‖ := by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    rw [← h₁, ← sub_eq_zero.mp h, norm_one] at hw
    exact lt_irrefl _ hw
  have hp : (fourier n t : ℂ) = fourier 1 t ^ n := by
    rw [fourier_apply, fourier_apply, ← Circle.coe_pow, ← AddCircle.toCircle_nsmul,
      ← natCast_zsmul, smul_smul, mul_one]
  rw [show (n - 1 / 2 : ℂ) = n + -1 / 2 by ring, Complex.cpow_add _ _ hne, Complex.cpow_natCast,
    ContinuousMap.mul_apply, he₀, ContinuousMap.pow_apply, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, hp, ← mul_assoc, ← mul_pow, mul_sub, mul_one, mul_left_comm, hz,
    mul_one, mul_comm]

/-- The map `y ↦ c (r y) x + i c (r (i y)) x` is antilinear and continuous, so it vanishes if it
vanishes on a sequence with dense span. -/
private theorem eq_zero_of_dense {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {c : h →ₗ[ℝ] (F →L[ℂ] F)} (hc : Continuous c)
    (r : h →L[ℝ] h) (x : F) {e : ℕ → h} (hd : Dense (Submodule.span ℂ (Set.range e) : Set h))
    (he : ∀ n, c (r (e n)) x + Complex.I • c (r (Complex.I • e n)) x = 0) (y : h) :
    c (r y) x + Complex.I • c (r (Complex.I • y)) x = 0 := by
  let A (y : h) : F := c (r y) x + Complex.I • c (r (Complex.I • y)) x
  have hadd (y y' : h) : A (y + y') = A y + A y' := by
    simp only [A, smul_add, map_add, add_apply]
    abel
  have hreal (a : ℝ) (y : h) : A (a • y) = a • A y := by
    simp only [A, smul_comm Complex.I a, map_smul, smul_apply, smul_add]
  have hI (y : h) : A (Complex.I • y) = -(Complex.I • A y) := by
    simp only [A, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_apply, smul_add, smul_neg]
    abel
  have hcont : Continuous A := by
    have h₁ : Continuous fun y ↦ c (r y) x :=
      (ContinuousLinearMap.apply ℂ F x).continuous.comp (hc.comp r.continuous)
    exact h₁.add ((h₁.comp (continuous_const_smul Complex.I)).const_smul Complex.I)
  let Y : Submodule ℂ h :=
    { carrier := {y | A y = 0}
      zero_mem' := by simp [A]
      add_mem' := fun {y y'} hy hy' ↦ by
        rw [Set.mem_ofPred_eq] at hy hy' ⊢
        rw [hadd, hy, hy', add_zero]
      smul_mem' := fun z y hy ↦ by
        rw [Set.mem_ofPred_eq] at hy ⊢
        rw [← Complex.re_add_im z, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, hadd,
          hreal, hreal, hI, hy, smul_zero, smul_zero, neg_zero, smul_zero, add_zero] }
  have h₁ : (Submodule.span ℂ (Set.range e) : Set h) ⊆ {y | A y = 0} :=
    Submodule.span_le (p := Y).mpr (Set.range_subset_iff.mpr he)
  exact closure_minimal h₁ (isClosed_eq hcont continuous_const) (hd y)

private theorem dense_span_single :
    Dense (Submodule.span ℂ (Set.range fun n ↦ (lp.single 2 n 1 : ℓ²)) : Set ℓ²) := fun y ↦ by
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) y) (.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  have h : (lp.single 2 n (y n) : ℓ²) = y n • lp.single 2 n 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

section orbit

variable {F K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {c : ℓ² →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- **The orbit for given operators `L₋₁`, `L₀`, `L₁`.** The operators act on a space `X` of vectors
that contains the vacuum. They enter only through their brackets with the modes and with each other,
their adjoints, their values on the vacuum, and the rule that an operator that anticommutes with all
modes commutes with `L₋₁`. -/
private theorem exists_orbit_of_operators (hc : IsFockRep c Ω) {j : K →ₗᵢ[ℂ] F}
    (hj : IsEvenPart c Ω j) {ψ : ℤ → (F →L[ℂ] F)}
    (hψ₀ : (√2 : ℂ) • ψ 0 = c (lp.single 2 0 1))
    (hψ : ∀ n : ℕ, 1 ≤ n → ψ n = fieldAnnihilation c (lp.single 2 n 1) ∧
      ψ (-n) = fieldCreation c (lp.single 2 n 1))
    (hpos : ∀ k, 1 ≤ k → ψ k Ω = 0)
    (hvac : (√2 : ℂ) • ψ 0 Ω = -(Complex.I • c (Complex.I • lp.single 2 0 1) Ω))
    (hodd : ∀ T : F →L[ℂ] F, (∀ f, T * c f = -(c f * T)) → ∀ k, T * ψ k = -(ψ k * T))
    (hη : ∀ k, c (Complex.I • lp.single 2 0 1) * ψ k = -(ψ k * c (Complex.I • lp.single 2 0 1)))
    {X : Submodule ℂ F} (hX : ∀ v, v ∈ X ↔ ∃ N : ℤ, ∀ k : ℤ, N ≤ k → ψ k v = 0)
    {ψX : ℤ → X →ₗ[ℂ] X} (hψX : ∀ k v, (ψX k v : F) = ψ k v) {Lm L₀ Lp : X →ₗ[ℂ] X}
    (hmode : ∀ (k : ℤ) (v : X), Lm (ψX k v) = ψX k (Lm v) - (k - 1 / 2 : ℂ) • ψX (k - 1) v)
    (h₀ : ∀ v, L₀ (Lm v) = Lm (L₀ v) + Lm v) (h₁ : ∀ v, Lp (Lm v) = Lm (Lp v) + (2 : ℂ) • L₀ v)
    (hadj : ∀ v v', inner ℂ (Lm v) v' = inner ℂ v (Lp v'))
    (hsymm : ∀ v v', inner ℂ (L₀ v) v' = inner ℂ v (L₀ v'))
    (hvacL : ∀ v : X, (∀ k, 1 ≤ k → ψX k v = 0) → L₀ v = (16 : ℂ)⁻¹ • v ∧ Lp v = 0)
    (hcomm : ∀ T : X →ₗ[ℂ] X, (∀ k v, T (ψX k v) = -ψX k (T v)) → ∀ v, T (Lm v) = Lm (T v)) :
    ∃ Φ : ℂ → F, Φ 0 = Ω ∧ ContinuousOn Φ (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, Φ w ∈ Set.range j) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, inner ℂ (Φ w) (Φ z) =
        Complex.exp (-(1 / 8) * Complex.log (1 - conj w * z))) ∧
      ∀ (g : mobiusCover) (r : ℓ² →L[ℝ] ℓ²), IsRamondAction g r → ∀ y : ℓ²,
        c (r y) (Φ (discAct g.1.1 0)) +
          Complex.I • c (r (Complex.I • y)) (Φ (discAct g.1.1 0)) = 0 := by
  have hs : (√2 : ℂ) ≠ 0 := by norm_cast; positivity
  -- An operator that anticommutes with the modes acts on `X` and commutes with `L₋₁` there.
  have hres (T : F →L[ℂ] F) (hT : ∀ k, T * ψ k = -(ψ k * T)) :
      ∃ T' : X →ₗ[ℂ] X, (∀ v, (T' v : F) = T v) ∧ ∀ v, T' (Lm v) = Lm (T' v) := by
    have hT' (k : ℤ) (v : F) : T (ψ k v) = -ψ k (T v) := DFunLike.congr_fun (hT k) v
    have hmaps (v : F) (hv : v ∈ X) : T v ∈ X := by
      obtain ⟨N, hN⟩ := (hX v).mp hv
      exact (hX _).mpr ⟨N, fun k hk ↦ by rw [← neg_eq_zero, ← hT', hN k hk, map_zero]⟩
    refine ⟨T.toLinearMap.restrict hmaps, fun v ↦ rfl, hcomm _ fun k v ↦ Subtype.ext ?_⟩
    change T (ψX k v) = -((ψX k _ : X) : F)
    rw [hψX, hψX, hT']
    rfl
  -- The descendants and the series.
  obtain ⟨u, hu₀, hu⟩ := exists_descendants Lm ⟨Ω, (hX Ω).mpr ⟨1, hpos⟩⟩
  have hvacX := hvacL (u 0) fun k hk ↦ Subtype.ext <| by
    rw [hψX, hu₀]
    exact hpos k hk
  obtain ⟨horth, hrec⟩ := inner_descendants h₀ h₁ hadj hsymm hvacX.1 hvacX.2 hu
  have huΩ : (u 0 : F) = Ω := congrArg Subtype.val hu₀
  have hnorm : ‖(u 0 : F)‖ = 1 := by rw [huΩ, hc.norm_vacuum]
  obtain ⟨Φ, hΦ₀, hΦ, hΦc, hΦg⟩ := exists_orbit_series (u := fun n ↦ (u n : F)) hnorm horth hrec
  have hle := norm_descendant_le_one (u := fun n ↦ (u n : F)) hnorm hrec
  refine ⟨Φ, hΦ₀.trans huΩ, hΦc, fun w hw ↦ ?_, hΦg, fun g r hr ↦ ?_⟩
  · -- The parity fixes all descendants.
    obtain ⟨P, -, -, hP, hPc⟩ := hc.exists_parity
    obtain ⟨P', hP', hPL⟩ := hres P (hodd P hPc)
    have hfix (n : ℕ) : P' (u n) = u n := by
      induction n with
      | zero => exact Subtype.ext (by rw [hP', huΩ, hP])
      | succ n ih =>
        refine smul_right_injective X (Nat.cast_add_one_ne_zero n : (n : ℂ) + 1 ≠ 0) ?_
        change (n + 1 : ℂ) • _ = (n + 1 : ℂ) • _
        rw [← map_smul, ← hu, hPL, ih]
    refine (hc.mem_range_iff hj hP hPc _).1.mpr ?_
    refine (P.hasSum (hΦ w hw)).unique ((hΦ w hw).congr_fun fun n ↦ ?_)
    rw [map_smul, ← hP', hfix]
  · -- The functions `ζ ^ n (1 - w / ζ) ^ (n - 1 / 2)`.
    have hw : ‖discAct g.1.1 0‖ < 1 := norm_discAct_lt_one _ (by simp)
    have hx := hΦ _ (mem_ball_zero_iff.mpr hw)
    generalize hwg : discAct g.1.1 0 = w at hw hx ⊢
    obtain ⟨C, hC₀, hC, hCr⟩ := hc.exists_circleField
    have hCψ (k : ℤ) : C (fourier k) = (√2 : ℂ) • ψ k := by
      rcases lt_trichotomy k 0 with h | rfl | h
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -n := ⟨k.natAbs, by omega⟩
        rw [(hC n (by omega)).2, (hψ n (by omega)).2]
      · rw [hC₀, hψ₀]
      · lift k to ℕ using h.le
        rw [(hC k (by omega)).1, (hψ k (by omega)).1]
    obtain ⟨b, hb₀, hb⟩ := Complex.exists_coeff_one_sub_cpow (-1 / 2)
    obtain ⟨e₀, -, he₀⟩ := ContinuousMap.exists_hasSum_one_sub_cpow hb₀ hb
      (x := w • (fourier (-1) : C(𝕋, ℂ))) (by rwa [norm_smul, fourier_norm, mul_one])
    have key (n : ℕ) (T : X →ₗ[ℂ] X) (T₀ : F →L[ℂ] F) (hT₀ : ∀ v : X, T₀ v = (√2 : ℂ) • (T v : F))
        (hTL : ∀ v, T (Lm v) = Lm (T v)) (hT : ψX n (u 0) = T (u 0)) :
        C (e₀ * (fourier 1 - ContinuousMap.const _ w) ^ n) (Φ w) = T₀ (Φ w) := by
      refine apply_orbit_series_eq hle C T₀ n (fun b hb₀ hb N ↦ ?_) hw hx
        (mul_sub_pow_apply hw he₀ n)
      have h := sum_antidiagonal_mode_descendant (n := n) hmode hu hb₀
        (by simpa only [Int.cast_natCast] using hb) hTL hT N
      rw [hT₀, ← h, Submodule.coe_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Submodule.coe_smul, hψX, hCψ, smul_apply, smul_comm]
    obtain ⟨η, hη', hηL⟩ := hres _ hη
    have key₀ : C e₀ (Φ w) = -(Complex.I • c (Complex.I • lp.single 2 0 1) (Φ w)) := by
      have h := key 0 (-((√2 : ℂ)⁻¹ • Complex.I • η))
        (-(Complex.I • c (Complex.I • lp.single 2 0 1))) (fun v ↦ ?_) (fun v ↦ ?_) ?_
      · rwa [pow_zero, mul_one] at h
      · change -(Complex.I • c _ (v : F)) = (√2 : ℂ) • -((√2 : ℂ)⁻¹ • Complex.I • (η v : F))
        rw [smul_neg, smul_inv_smul₀ hs, hη']
      · simp only [LinearMap.neg_apply, LinearMap.smul_apply, hηL, map_neg, map_smul]
      · refine Subtype.ext (smul_right_injective F hs ?_)
        change (√2 : ℂ) • (ψX 0 (u 0) : F) =
          (√2 : ℂ) • -((√2 : ℂ)⁻¹ • Complex.I • (η (u 0) : F))
        rw [hψX, hη', huΩ, hvac, smul_neg, smul_inv_smul₀ hs]
    have keyₙ (n : ℕ) : C (e₀ * (fourier 1 - ContinuousMap.const _ w) ^ (n + 1)) (Φ w) = 0 := by
      refine key (n + 1) 0 0 (fun v ↦ by simp) (fun v ↦ by simp) (Subtype.ext ?_)
      rw [hψX, huΩ, hpos _ (by omega)]
      rfl
    -- The functions of the moved field.
    let Z : Submodule ℂ C(𝕋, ℂ) := ((ContinuousLinearMap.apply ℂ F (Φ w)).comp C).ker
    subst hwg
    obtain ⟨G, hG, hG₀, hGn⟩ := exists_fourier_eq_sqrt_deriv_mul g (Z := Z)
      (ContinuousLinearMap.isClosed_ker _) he₀ keyₙ
    obtain ⟨hr₀, hrn⟩ := hCr g r hr G hG
    have hG₀' : C (G 0) (Φ (discAct g.1.1 0)) = C e₀ (Φ (discAct g.1.1 0)) := by
      have h : C (G 0 - e₀) (Φ (discAct g.1.1 0)) = 0 := hG₀
      rwa [map_sub, sub_apply, sub_eq_zero] at h
    refine eq_zero_of_dense (continuous_field hc.isSelfAdjoint hc.mul_self) r _ dense_span_single
      fun n ↦ ?_
    rcases n with _ | n
    · have h : r (Complex.I • lp.single 2 0 1) = Complex.I • lp.single 2 0 1 := hr.1
      change c (r (lp.single 2 0 1)) _ + Complex.I • c (r (Complex.I • lp.single 2 0 1)) _ = 0
      rw [h, hr₀, hG₀', key₀, neg_add_cancel]
    · have h := DFunLike.congr_fun (hrn (n + 1) (by omega)) (Φ (discAct g.1.1 0))
      have h' : C (G (n + 1)) (Φ (discAct g.1.1 0)) = 0 := hGn n
      rw [smul_apply, h', smul_zero] at h
      exact h.symm

end orbit

/-- The unit vectors of `ℓ²(ℕ)` are orthonormal. -/
private theorem orthonormal_single : Orthonormal ℂ fun n ↦ (lp.single 2 n 1 : ℓ²) := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  rw [lp.inner_single_left]
  split_ifs with h
  · subst h
    simp
  · rw [lp.single_apply_ne _ _ _ h, inner_zero_right]

/-- **The orbit of the vacuum of the periodic fermion.** There is a continuous map `Φ` of the open
unit disc into the even part, with `Φ 0 = Ω₂` and `⟪Φ w, Φ z⟫ = (1 - conj w z) ^ (-1 / 8)`, such
that `Φ (g · 0)` is annihilated by the annihilation part of the field moved by `g`, for every `g` of
the covering group of the Möbius group. `module: ramond-vacuum-orbit.exists` -/
theorem IsFockRep.exists_ramond_orbit {F₂ K : Type*} [NormedAddCommGroup F₂]
    [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j₂ : K →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂) :
    ∃ Φ : ℂ → F₂, Φ 0 = Ω₂ ∧ ContinuousOn Φ (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ w ∈ Set.range j₂) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ z ∈ Metric.ball (0 : ℂ) 1, inner ℂ (Φ w) (Φ z) =
        Complex.exp (-(1 / 8) * Complex.log (1 - starRingEnd ℂ w * z))) ∧
      ∀ (g : mobiusCover) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
        IsRamondAction g r → ∀ y : lp (fun _ : ℕ ↦ ℂ) 2,
          c₂ (r y) (Φ (discAct g.1.1 0)) +
            Complex.I • c₂ (r (Complex.I • y)) (Φ (discAct g.1.1 0)) = 0 := by
  obtain ⟨ψ, ⟨hψ₀, hψ⟩, hanti, hadj, hpos, hvac, hodd, hη⟩ :=
    hc₂.exists_ramondModes orthonormal_single
  have hanti' (j k : ℤ) (v : F₂) : ψ j (ψ k v) + ψ k (ψ j v) = if j + k = 0 then v else 0 := by
    have h := DFunLike.congr_fun (hanti j k) v
    split_ifs at h ⊢ <;> exact h
  have hmap (j : ℤ) (v : F₂) (hv : v ∈ finiteModeSpace ψ) : ψ j v ∈ finiteModeSpace ψ := by
    obtain ⟨N, hN⟩ := hv
    refine ⟨max N (1 - j), fun k hk ↦ ?_⟩
    have h := hanti' j k v
    rwa [hN k (le_of_max_le_left hk), map_zero, zero_add,
      ite_eq_right (by have := le_of_max_le_right hk; omega)] at h
  let ψX : ℤ → Module.End ℂ (finiteModeSpace ψ) := fun j ↦ (ψ j).toLinearMap.restrict (hmap j)
  have hψX : IsFermionModes 0 ψX :=
    { anticomm := fun j k ↦ LinearMap.ext fun v ↦ Subtype.ext <| by
        rw [add_zero]
        refine (hanti' j k v).trans ?_
        split_ifs <;> rfl
      eventually_zero := fun ⟨v, N, hN⟩ ↦ ⟨N, fun k hk ↦ Subtype.ext (hN k hk)⟩ }
  have hrel (m n : ℤ) (v : finiteModeSpace ψ) : hψX.virasoro m (hψX.virasoro n v) =
      hψX.virasoro n (hψX.virasoro m v) + (((m : ℂ) - n) • hψX.virasoro (m + n) v +
        ((((m : ℂ) ^ 3 - m) / 12) * if m + n = 0 then 1 else 0) • (2 : ℂ)⁻¹ • v) :=
    sub_eq_iff_eq_add'.mp (LinearMap.congr_fun (hψX.isVirasoro m n) v)
  refine exists_orbit_of_operators hc₂ hj₂ hψ₀ hψ hpos hvac hodd hη (fun v ↦ mem_finiteModeSpace)
    (ψX := ψX) (fun k v ↦ rfl) (Lm := hψX.virasoro (-1)) (L₀ := hψX.virasoro 0)
    (Lp := hψX.virasoro 1) (fun k v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_) (fun v v' ↦ ?_) (fun v v' ↦ ?_)
    (fun v hv ↦ ?_) fun T hT v ↦ ?_
  · have h : hψX.virasoro (-1) (ψX k v) - ψX k (hψX.virasoro (-1) v) =
        (-(((-1 : ℤ) : ℂ) / 2 + (k + ((0 : ℤ) : ℂ) / 2))) • ψX (k + -1) v :=
      LinearMap.congr_fun (hψX.lie_virasoro_mode (-1) k) v
    rw [sub_eq_iff_eq_add'.mp h, sub_eq_add_neg (ψX k _), ← neg_smul, sub_eq_add_neg k]
    congr 2
    push_cast
    ring
  · rw [hrel 0 (-1)]
    norm_num
  · rw [hrel 1 (-1)]
    norm_num
  · exact hψX.inner_virasoro_left (fun k v w ↦ by rw [sub_zero]; exact hadj k v w) (-1) v v'
  · exact hψX.inner_virasoro_left (fun k v w ↦ by rw [sub_zero]; exact hadj k v w) 0 v v'
  · obtain ⟨h₁, h₂, -⟩ := hψX.virasoro_vacuum (Ω := v) fun k hk ↦ hv k (by omega)
    exact ⟨by simpa using h₂, h₁ 1 le_rfl⟩
  · have hT' (k n : ℤ) (v : finiteModeSpace ψ) : T (ψX n (ψX k v)) = ψX n (ψX k (T v)) := by
      rw [hT, hT, map_neg, neg_neg]
    rw [hψX.virasoro_apply, hψX.virasoro_apply, map_add, map_smul,
      map_finsum T (hψX.finite_support (-1) v)]
    congr 1
    refine finsum_congr fun k ↦ ?_
    split_ifs
    · rw [map_smul, hT']
    · exact map_zero T

end CftAnyons
