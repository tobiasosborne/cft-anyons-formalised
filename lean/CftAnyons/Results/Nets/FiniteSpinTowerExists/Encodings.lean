/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EnergyBand
public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.StripUnitary
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import CftAnyons.ForMathlib.IsometryCompression
import CftAnyons.Results.Nets.CovariantPolarCode
import CftAnyons.Results.Nets.CutoffBands
import CftAnyons.Results.Nets.FiniteCodeComparison
import CftAnyons.Results.Nets.SpinEnergy

/-! # Finite encodings and energies of one covariant list

One representation space `K` with isometric encodings `M k` into the spaces `𝒟 k` is cut down to the
smaller spaces `𝒦 k` that sit in `𝒟 k` by isometries `e k`. The vacuum of a net and each of its
sectors are such lists, over the same `𝒦 k`, `𝒟 k` and `e k`. The statements speak of one list, so
that no common type of the representation spaces is needed. -/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace

namespace CftAnyons

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Energy bands of a heat above thresholds `r k ≤ 1` outside its spectrum that decrease to zero.
They are nested, of finite rank and exhaust the space. A heat without the eigenvalue one may have
empty bands at the first stages. Auxiliary to `module: finite-spin-tower-exists.exists`. -/
theorem exists_energy_bands {X : K →L[ℂ] K} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) (htr : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤) :
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k ∧ r k ≤ 1 ∧ r k ∉ spectrum ℝ X) ∧
      (∀ k, IsStarProjection (energyBand X (r k)) ∧
        FiniteDimensional ℂ (LinearMap.range (energyBand X (r k)).toLinearMap)) ∧
      (∀ k, energyBand X (r (k + 1)) ∘L energyBand X (r k) = energyBand X (r k)) ∧
      ∀ ξ, Tendsto (fun k ↦ energyBand X (r k) ξ) atTop (𝓝 ξ) := by
  have htrace : extendedTraceNorm X ≠ ⊤ := by
    simpa only [CFC.rpow_one X h0] using htr 1 one_pos
  obtain ⟨r, hranti, hrzero, hr⟩ :=
    exists_strictAnti_band_thresholds X h0 h1 htrace (fun _ ↦ 1) (fun _ ↦ one_pos)
  exact ⟨r, hr, fun k ↦ energyBand_isStarProjection_finiteDimensional X h0 htrace (r k)
      (hr k).1 (hr k).2.2,
    fun k ↦ energyBand_comp_energyBand_of_le X _ _ (hr k).2.2 (hr (k + 1)).2.2
      (hranti (Nat.lt_succ_self k)).le,
    tendsto_energyBand_apply X h0 hinj r (fun k ↦ ⟨(hr k).1, (hr k).2.2⟩) hrzero⟩

section OneStage

variable {𝒦 𝒟 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
  [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]

/-- An operator with initial projection `P` does not see the complement of `P`.
Auxiliary to `module: finite-spin-tower-exists.exists`. -/
theorem comp_eq_self_of_adjoint_comp_eq {T : K →L[ℂ] 𝒦} {P : K →L[ℂ] K} (hP : IsStarProjection P)
    (hT : T† ∘L T = P) : T ∘L P = T := by
  apply ContinuousLinearMap.ext
  intro x
  change T (P x) = T x
  rw [← sub_eq_zero, ← map_sub]
  have hx : P x - x ∈ T.ker := by
    rw [← T.ker_adjoint_comp_self, hT]
    change P (P x - x) = 0
    rw [map_sub, ← comp_apply]
    change (P * P) x - P x = 0
    rw [hP.isIdempotentElem.eq, sub_self]
  exact hx

/-- The strip unitary of an injective positive heat commutes with the heat. -/
private theorem stripUnitary_comp_heat_comm (X : K →L[ℂ] K)
    (hX : 0 ≤ X) (hinj : Function.Injective X) (t : ℝ) :
    stripUnitary X t ∘L X = X ∘L stripUnitary X t := by
  let U := stripUnitary X t
  have hsa := IsSelfAdjoint.of_nonneg hX
  have hd : DenseRange X := by
    change Dense ((LinearMap.range X.toLinearMap : Submodule ℂ K) : Set K)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      hsa.isStarNormal.orthogonal_range]
    exact LinearMap.ker_eq_bot.mpr hinj
  have hUX := stripUnitary_comp X t (exists_stripUnitary X t)
  have hc : Commute (U ∘L X) X := by
    change Commute (stripUnitary X t ∘L X) X
    rw [hUX]
    simpa only [cfc_id ℂ X hsa.isStarNormal] using
      cfc_commute_cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) id X
  have hc' : (U ∘L X) ∘L X = (X ∘L U) ∘L X := by
    rw [comp_assoc X U X]
    exact hc.eq
  apply DFunLike.coe_injective
  apply Continuous.ext_on hd (U ∘L X).continuous (X ∘L U).continuous
  rintro _ ⟨x, rfl⟩
  exact DFunLike.congr_fun hc' x

/-- The energy on the finite space of an encoding `T` of the band of the heat `X` above `r`, with
the energy `c` on the complement of the code. It commutes with the shift `S`, and on the code its
heat and its time evolution are those of `X`. The band may be zero.
Auxiliary to `module: finite-spin-tower-exists.exists`. -/
theorem exists_encoded_energy {X : K →L[ℂ] K} (h0 : 0 ≤ X) (h1 : X ≤ 1)
    (hinj : Function.Injective X) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrX : r ∉ spectrum ℝ X)
    {T : K →L[ℂ] 𝒦} (hP : IsStarProjection (energyBand X r)) (hT : T† ∘L T = energyBand X r)
    {S : 𝒦 →L[ℂ] 𝒦} (hS : S ∈ unitary (𝒦 →L[ℂ] 𝒦)) {W : K →L[ℂ] K} (hW : W ∈ unitary (K →L[ℂ] K))
    (hST : S ∘L T = T ∘L W) (hWX : W ∘L X = X ∘L W) {c : ℝ} (hc : -Real.log r ≤ c) :
    ∃ E : 𝒦 →L[ℂ] 𝒦, 0 ≤ E ∧ E ≤ (c : ℂ) • 1 ∧ S ∘L E = E ∘L S ∧
      (∀ t : ℝ, 0 ≤ t → exp (-(t : ℂ) • E) =
        T ∘L (X ^ t) ∘L T† + (Real.exp (-(t * c)) : ℂ) • (1 - T ∘L T†)) ∧
      ∀ t : ℝ, exp (((t : ℂ) * Complex.I) • E) ∘L T = T ∘L stripUnitary X t := by
  obtain ⟨B, hB0, hBa, hBP, hPB, hBR, hBheat, hBtime⟩ := exists_band_generator X h0 h1 r hr hr1 hrX
  set P := energyBand X r
  have hTP : T ∘L P = T := comp_eq_self_of_adjoint_comp_eq hP hT
  have hPT : P ∘L T† = T† := by
    have h := congrArg adjoint hTP
    rwa [adjoint_comp, ← star_eq_adjoint P, hP.isSelfAdjoint.star_eq] at h
  have ha : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.le hr1)
  have hE := spinEnergy_nonneg_and_le T P hP hT B c hB0
    (hBa.trans (smul_le_smul_of_nonneg_right (by exact_mod_cast hc) zero_le_one)) (ha.trans hc)
  refine ⟨T ∘L B ∘L T† + (c : ℂ) • (1 - T ∘L T†), hE.1, hE.2,
    spinEnergy_commute T B c W S hW hS hST (hBR W hWX), fun t ht ↦ ?_, fun t ↦ ?_⟩
  · rw [spinEnergy_exp T P hP hT B hBP hPB]
    have hh := congrArg (fun M ↦ M ∘L T†) (hBheat t ht)
    simp only [comp_assoc, hPT] at hh
    rw [hh, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, neg_mul]
  · rw [spinEnergy_exp_comp T P hP hT B hBP hPB]
    let U := stripUnitary X t
    let z := (t : ℂ) * Complex.I
    have hPE : P ∘L exp (z • B) = exp (z • B) ∘L P := by
      apply Commute.exp_right (show Commute P (z • B) from ?_)
      change P ∘L (z • B) = (z • B) ∘L P
      rw [comp_smul, smul_comp, hPB, hBP]
    have hPU := comp_energyBand_comm X r U (stripUnitary_comp_heat_comm X h0 hinj t)
    change T ∘L exp (z • B) = T ∘L U
    calc
      T ∘L exp (z • B) = T ∘L (exp (z • B) ∘L P) := by rw [← hPE, ← comp_assoc, hTP]
      _ = T ∘L (U ∘L P) := by rw [hBtime t]
      _ = T ∘L U := by rw [hPU, ← comp_assoc, hTP]

/-- An encoding `M` of `K` in `𝒟` whose band `P` lies up to `ε` in the range of the isometry `e` is
close to an encoding `T` in `𝒦` with the initial projection `P` and the same covariance.
Auxiliary to `module: finite-spin-tower-exists.exists`. -/
private theorem exists_cut_encoding {e : 𝒦 →L[ℂ] 𝒟} (he : e† ∘L e = 1)
    {Y : 𝒟 →L[ℂ] 𝒟} (hY : Y ∈ unitary (𝒟 →L[ℂ] 𝒟))
    {S : 𝒦 →L[ℂ] 𝒦} (hS : S ∈ unitary (𝒦 →L[ℂ] 𝒦)) (hYe : Y ∘L e = e ∘L S)
    {M : K →L[ℂ] 𝒟} (hM : M† ∘L M = 1) {W : K →L[ℂ] K} (hW : W ∈ unitary (K →L[ℂ] K))
    (hYM : Y ∘L M = M ∘L W) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) (hWP : W ∘L P = P ∘L W) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hcut : ‖(1 - e ∘L e†) ∘L M ∘L P‖ ≤ ε) :
    ∃ T : K →L[ℂ] 𝒦, T† ∘L T = P ∧ S ∘L T = T ∘L W ∧ ‖e ∘L T - M ∘L P‖ ≤ 2 * ε := by
  have hQ : IsStarProjection (e ∘L e†) := by
    refine ⟨?_, ?_⟩
    · change (e ∘L e†) ∘L (e ∘L e†) = e ∘L e†
      rw [comp_assoc, ← comp_assoc (e†) e, he, one_def, id_comp]
    · change star (e ∘L e†) = e ∘L e†
      rw [star_eq_adjoint, adjoint_comp, adjoint_adjoint]
  have hYQ : Y ∘L (e ∘L e†) = (e ∘L e†) ∘L Y := by
    have hSS : S ∘L S† = 1 := Unitary.mul_star_self_of_mem hS
    have hYY : Y† ∘L Y = 1 := Unitary.star_mul_self_of_mem hY
    have h : S† ∘L e† = e† ∘L Y† := by
      simpa only [adjoint_comp] using (congrArg adjoint hYe).symm
    have h' : S ∘L e† = e† ∘L Y := by
      calc
        S ∘L e† = S ∘L (e† ∘L Y†) ∘L Y := by rw [comp_assoc, hYY, one_def, comp_id]
        _ = (S ∘L S†) ∘L e† ∘L Y := by rw [← h]; simp only [comp_assoc]
        _ = e† ∘L Y := by rw [hSS, one_def, id_comp]
    rw [← comp_assoc, hYe, comp_assoc, h', comp_assoc]
  obtain ⟨V, hV, hQV, hYV, herr⟩ := exists_covariant_polar_code M hM P hP _ hQ ε hε hε1 hcut W Y
    hW hY hYM hWP hYQ
  have heT : e ∘L (e† ∘L V) = V := by rw [← comp_assoc]; exact hQV
  refine ⟨e† ∘L V, ?_, ?_, ?_⟩
  · rw [adjoint_comp, adjoint_adjoint, comp_assoc, heT, hV]
  · have hs : e ∘L (S ∘L (e† ∘L V)) = e ∘L ((e† ∘L V) ∘L W) := by
      rw [← comp_assoc e S, ← hYe, comp_assoc, ← comp_assoc e (e† ∘L V), heT, hYV]
    simpa only [← comp_assoc, he, one_def, id_comp] using congrArg (fun Z ↦ e† ∘L Z) hs
  · rw [heT]
    refine herr.trans ?_
    rw [pow_two, two_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right hε hε1.le)

end OneStage

/-- The finite encodings of one covariant list. The spaces `𝒦 k` sit in `𝒟 k` by isometries `e k`,
their refinements `L k` approximate the contractions `V k` up to `ε k`, and the bands `P k` of the
list lie in the range of `e k` up to `ε k`. Then the list has covariant encodings `T k` in `𝒦 k`
with the initial projections `P k` and summable refinement errors, which are close to the given
ones. Auxiliary to `module: finite-spin-tower-exists.exists`. -/
theorem exists_finite_encodings {𝒦 𝒟 : ℕ → Type*}
    [∀ k, NormedAddCommGroup (𝒦 k)] [∀ k, InnerProductSpace ℂ (𝒦 k)] [∀ k, CompleteSpace (𝒦 k)]
    [∀ k, NormedAddCommGroup (𝒟 k)] [∀ k, InnerProductSpace ℂ (𝒟 k)] [∀ k, CompleteSpace (𝒟 k)]
    {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k) (hε1 : ∀ k, ε k < 1) (hεs : Summable ε)
    {e : ∀ k, 𝒦 k →L[ℂ] 𝒟 k} (he : ∀ k, (e k)† ∘L e k = 1)
    {Y : ∀ k, 𝒟 k →L[ℂ] 𝒟 k} (hY : ∀ k, Y k ∈ unitary (𝒟 k →L[ℂ] 𝒟 k))
    {S : ∀ k, 𝒦 k →L[ℂ] 𝒦 k} (hS : ∀ k, S k ∈ unitary (𝒦 k →L[ℂ] 𝒦 k))
    (hYe : ∀ k, Y k ∘L e k = e k ∘L S k)
    {V : ∀ k, 𝒟 k →L[ℂ] 𝒟 (k + 1)} (hV : ∀ k, ‖V k‖ ≤ 1) {L : ∀ k, 𝒦 k →L[ℂ] 𝒦 (k + 1)}
    (hL : ∀ k, ‖e (k + 1) ∘L L k - V k ∘L e k‖ ≤ ε k)
    {M : ∀ k, K →L[ℂ] 𝒟 k} (hM : ∀ k, (M k)† ∘L M k = 1)
    {W : ℕ → K →L[ℂ] K} (hW : ∀ k, W k ∈ unitary (K →L[ℂ] K))
    (hYM : ∀ k, Y k ∘L M k = M k ∘L W k)
    (hMs : Summable fun k ↦ ‖V k ∘L M k - M (k + 1)‖)
    {P : ℕ → K →L[ℂ] K} (hP : ∀ k, IsStarProjection (P k)) (hnest : ∀ k, P (k + 1) ∘L P k = P k)
    (hWP : ∀ k, W k ∘L P k = P k ∘L W k)
    (hcut : ∀ k, ‖(1 - e k ∘L (e k)†) ∘L M k ∘L P k‖ ≤ ε k) :
    ∃ T : ∀ k, K →L[ℂ] 𝒦 k, (∀ k, (T k)† ∘L T k = P k) ∧ (∀ k, S k ∘L T k = T k ∘L W k) ∧
      (Summable fun k ↦ ‖L k ∘L T k - T (k + 1) ∘L P k‖) ∧
      Tendsto (fun k ↦ ‖e k ∘L T k - M k ∘L P k‖) atTop (𝓝 0) := by
  choose T hT hST herr using fun k ↦ exists_cut_encoding (he k) (hY k) (hS k) (hYe k) (hM k)
    (hW k) (hYM k) (hP k)
    (hWP k) (hε k) (hε1 k) (hcut k)
  refine ⟨T, hT, hST, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (f := fun k ↦ 3 * ε k + 2 * ε (k + 1) + ‖V k ∘L M k - M (k + 1)‖) (fun k ↦ ?_)
      (((hεs.mul_left 3).add (((summable_nat_add_iff 1).2 hεs).mul_left 2)).add hMs)
    have hb := norm_comp_sub_comp_le_four (e k) (e (k + 1)) (he (k + 1)) (T k) (T (k + 1)) (M k)
      (M (k + 1)) (P k) (P (k + 1)) (hP k) (hT k) (hnest k) (L k) (V k) (hV k)
    rw [norm_sub_rev (M (k + 1) ∘L P (k + 1))] at hb
    exact hb.trans (by linarith [hL k, herr k, herr (k + 1)])
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) herr ?_
    simpa only [mul_zero] using hεs.tendsto_atTop_zero.const_mul 2

end CftAnyons
