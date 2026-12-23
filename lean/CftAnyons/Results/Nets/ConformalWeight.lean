/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MobiusSector
public import CftAnyons.Defs.StripUnitary
import CftAnyons.ForMathlib.HilbertBasisDiagonal
import CftAnyons.ForMathlib.OneParameterWeights
import CftAnyons.Results.Limits.SmearedProbe

/-!
# The conformal weight, the full turn and the heat of a sector

Module `conformal-weight`. In an irreducible Möbius covariant sector the full turn of the covering
group is a scalar, so the weights of the rotations lie in one class modulo one. They span a dense
subspace, and positive energy bounds them from below. So there is a least weight, the conformal
weight. If the heat has finite trace, then the sector is an irreducible covariant sector of the net
on the circle whose spin is the conformal weight.

## Main results

* `CftAnyons.LocalMobiusNet.IsMobiusSector.exists_conformalWeight`: the conformal weight exists.
* `CftAnyons.LocalMobiusNet.IsMobiusSector.rot_one`: the full turn and the weights.
* `CftAnyons.LocalMobiusNet.IsMobiusSector.exists_heat`: the heat.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace CftAnyons

open mobiusCover

section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem rot_zero : rot 0 = 1 := by simpa using rot_add 0 0

/-- Weight spaces of different weights are orthogonal. -/
private theorem orthogonalFamily_coverWeightSpace (V : mobiusCover →* unitary (K →L[ℂ] K)) :
    OrthogonalFamily ℂ (fun a ↦ coverWeightSpace V a) fun a ↦ (coverWeightSpace V a).subtypeₗᵢ := by
  intro a b hab ξ η
  have h := ContinuousLinearMap.inner_map_map_of_mem_unitary (V (rot (1 / (2 * (b - a))))).2
    (ξ : K) (η : K)
  rw [ξ.2, η.2, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.exp_conj,
    ← Complex.exp_add] at h
  have hb : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.symm)
  have he : (starRingEnd ℂ) (2 * Real.pi * a * (1 / (2 * (b - a)) : ℝ) * Complex.I) +
      2 * Real.pi * b * (1 / (2 * (b - a)) : ℝ) * Complex.I = Real.pi * Complex.I := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    push_cast
    field_simp
    ring
  rw [he, Complex.exp_pi_mul_I, neg_one_mul, neg_eq_self] at h
  exact h

end

namespace LocalMobiusNet.IsMobiusSector

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : LocalMobiusNet H}
  {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {V : mobiusCover →* unitary (K →L[ℂ] K)}

private theorem continuous_rot (hV : A.IsMobiusSector π V) (ξ : K) :
    Continuous fun x ↦ (V (rot x) : K →L[ℂ] K) ξ :=
  (hV.continuous ξ).comp mobiusCover.continuous_rot

/-- The full turn is a scalar of modulus one. -/
private theorem exists_rot_one (hV : A.IsMobiusSector π V) :
    ∃ s : ℝ, (V (rot 1) : K →L[ℂ] K) = Complex.exp (2 * Real.pi * s * Complex.I) • 1 := by
  have := hV.nontrivial
  have hp : toMobius (rot 1) = 1 := by rw [toMobius_rot, mul_one, mobiusRot_two_pi]
  obtain ⟨z, hz⟩ := hV.irreducible (V (rot 1)) fun I a ha ↦ by
    have h := hV.covariant (rot 1) I a ha
    rw [hp, one_smul, map_one, OneMemClass.coe_one, star_one, one_mul, mul_one] at h
    have hu : star (V (rot 1) : K →L[ℂ] K) * V (rot 1) = 1 := Unitary.coe_star_mul_self _
    change _ * _ = _ * _
    conv_rhs => rw [← h]
    rw [mul_assoc _ (star _), hu, mul_one]
  have hn : ‖z‖ = 1 := by
    have h := CStarRing.norm_coe_unitary (V (rot 1))
    rwa [hz, norm_smul, norm_one, mul_one] at h
  refine ⟨Complex.arg z / (2 * Real.pi), hz.trans ?_⟩
  congr 1
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hn, Complex.ofReal_one, one_mul] at h
  conv_lhs => rw [← h]
  congr 1
  push_cast
  field_simp

/-- A vector orthogonal to all weight spaces is zero. -/
private theorem eq_zero_of_forall_coverWeightSpace (hV : A.IsMobiusSector π V) {η : K}
    (hη : ∀ a, ∀ ξ ∈ coverWeightSpace V a, ⟪η, ξ⟫_ℂ = 0) : η = 0 := by
  obtain ⟨s, hs⟩ := hV.exists_rot_one
  exact ContinuousLinearMap.eq_zero_of_forall_inner_weight_eq_zero
    (U := fun x ↦ (V (rot x) : K →L[ℂ] K)) (fun x y ↦ by rw [rot_add, map_mul]; rfl)
    (by rw [rot_zero, map_one]; rfl) hs hV.continuous_rot hη

/-- Two weights differ by an integer. -/
private theorem exists_int_of_ne_bot {s : ℝ}
    (hs : (V (rot 1) : K →L[ℂ] K) = Complex.exp (2 * Real.pi * s * Complex.I) • 1) {a : ℝ}
    (ha : coverWeightSpace V a ≠ ⊥) : ∃ n : ℤ, a = s + n := by
  obtain ⟨ξ, hξ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  have h := hξ 1
  rw [hs] at h
  have h1 := smul_left_injective ℂ h0 h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1.symm
  refine ⟨n, ?_⟩
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have : (a : ℂ) = s + n := mul_left_cancel₀ hc (by push_cast at hn; linear_combination hn)
  exact_mod_cast this

/-- A Hilbert basis of weight vectors, indexed by the weight and a number below its
multiplicity. -/
private theorem exists_hilbertBasis (hV : A.IsMobiusSector π V)
    (hf : ∀ a, FiniteDimensional ℂ (coverWeightSpace V a)) :
    ∃ b : HilbertBasis (Σ a : ℝ, Fin (Module.finrank ℂ (coverWeightSpace V a))) ℂ K,
      ∀ i, b i ∈ coverWeightSpace V i.1 := by
  let c (a : ℝ) := stdOrthonormalBasis ℂ (coverWeightSpace V a)
  have hon := (orthogonalFamily_coverWeightSpace V).orthonormal_sigma_orthonormal
    fun a ↦ (c a).orthonormal
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hon ((Submodule.eq_bot_iff _).mpr fun η hη ↦
    hV.eq_zero_of_forall_coverWeightSpace fun a ξ hξ ↦ ?_), fun i ↦ ?_⟩
  · have h := congrArg (fun v : coverWeightSpace V a ↦ ⟪η, (v : K)⟫_ℂ) ((c a).sum_repr ⟨ξ, hξ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right] at h
    rw [← h]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : ⟪η, (c a j : K)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ η).mp hη _ (Submodule.subset_span ⟨⟨a, j⟩, rfl⟩)
    rw [hj, mul_zero]
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact (c i.1 i.2).2

end

/-- Let `(π, V)` be an irreducible Möbius covariant sector with positive energy of a local
Möbius-covariant net. Then `V` has a conformal weight `h`, that is, the set of the real numbers
whose weight space is not zero has a least element `h`, and `h ≥ 0`.
`module: conformal-weight.exists` -/
theorem exists_conformalWeight
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {V : mobiusCover →* unitary (K →L[ℂ] K)}
    (hV : A.IsMobiusSector π V) : ∃ h : ℝ, 0 ≤ h ∧ HasConformalWeight V h := by
  have := hV.nontrivial
  have hnonneg {a : ℝ} (ha : coverWeightSpace V a ≠ ⊥) : 0 ≤ a :=
    not_lt.mp fun h ↦ ha (hV.positiveEnergy a h)
  obtain ⟨s, hs⟩ := hV.exists_rot_one
  obtain ⟨η, hη⟩ := exists_ne (0 : K)
  obtain ⟨a, ha⟩ : ∃ a, coverWeightSpace V a ≠ ⊥ := by
    by_contra! h
    exact hη (hV.eq_zero_of_forall_coverWeightSpace fun a ξ hξ ↦ by
      rw [h a, Submodule.mem_bot] at hξ
      simp [hξ])
  obtain ⟨k, rfl⟩ := exists_int_of_ne_bot hs ha
  obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd
    (P := fun n : ℤ ↦ coverWeightSpace V (s + n) ≠ ⊥)
    ⟨⌊-s⌋, fun n hn ↦ Int.floor_le_iff.mpr (by linarith [hnonneg hn])⟩ ⟨k, ha⟩
  refine ⟨s + m, hnonneg hm, hm, fun b hb ↦ ?_⟩
  obtain ⟨n, rfl⟩ := exists_int_of_ne_bot hs hb
  have : (m : ℝ) ≤ n := by exact_mod_cast hmin n hb
  linarith

/-- Let `(π, V)` be an irreducible Möbius covariant sector with positive energy of a local
Möbius-covariant net, and let `h` be the conformal weight of `V`. Then `V` of the rotation by one
turn is the scalar `exp (2πih)`, and every weight of `V` is `h + n` with a natural number `n`. It is
not claimed that every `h + n` is a weight. `module: conformal-weight.turn` -/
theorem rot_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {V : mobiusCover →* unitary (K →L[ℂ] K)}
    (hV : A.IsMobiusSector π V) {h : ℝ} (hh : HasConformalWeight V h) :
    (V (rot 1) : K →L[ℂ] K) = Complex.exp (2 * Real.pi * h * Complex.I) • 1 ∧
      ∀ a : ℝ, coverWeightSpace V a ≠ ⊥ → ∃ n : ℕ, a = h + n := by
  obtain ⟨s, hs⟩ := hV.exists_rot_one
  obtain ⟨m, hm⟩ := exists_int_of_ne_bot hs hh.1
  refine ⟨hs.trans ?_, fun a ha ↦ ?_⟩
  · congr 1
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨-m, ?_⟩
    rw [hm]
    push_cast
    ring
  · obtain ⟨n, hn⟩ := exists_int_of_ne_bot hs ha
    have hle : m ≤ n := by exact_mod_cast (by linarith [hh.2 ha] : (m : ℝ) ≤ n)
    obtain ⟨k, rfl⟩ := Int.le.dest hle
    exact ⟨k, by rw [hn, hm]; push_cast; ring⟩

/-- Let `(π, V)` be an irreducible Möbius covariant sector with positive energy of a local
Möbius-covariant net. Assume that `V` has trace-class heat and that `h` is its conformal weight.
Then there is exactly one bounded operator `X`, the heat `exp (-L₀)`, with these properties. It
multiplies every vector of weight `a` by `exp (-a)`. With `X` as heat and the rotations
`x ↦ V (rot x)`, `π` is an irreducible covariant sector of spin `h` of the net on the circle. And
`V (rot x)` is the strip unitary of `X` at time `2πx`. `module: conformal-weight.heat` -/
theorem exists_heat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {V : mobiusCover →* unitary (K →L[ℂ] K)}
    (hV : A.IsMobiusSector π V) (ht : HasTraceClassHeat V) {h : ℝ} (hh : HasConformalWeight V h) :
    ∃! X : K →L[ℂ] K,
      (∀ a : ℝ, ∀ ξ ∈ coverWeightSpace V a, X ξ = (Real.exp (-a) : ℂ) • ξ) ∧
      A.toCircleNet.IsCovariantSector (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) π
        (fun x ↦ V (rot x)) X h ∧
      ∀ x : ℝ, (V (rot x) : K →L[ℂ] K) = stripUnitary X (2 * Real.pi * x) := by
  obtain ⟨b, hb⟩ := hV.exists_hilbertBasis ht.finiteDimensional
  have hpos (i : Σ a : ℝ, Fin (Module.finrank ℂ (coverWeightSpace V a))) : 0 ≤ i.1 :=
    not_lt.mp fun hi ↦ b.orthonormal.ne_zero i <| by
      have h := hb i
      rwa [hV.positiveEnergy _ hi, Submodule.mem_bot] at h
  have hle (i : Σ a : ℝ, Fin (Module.finrank ℂ (coverWeightSpace V a))) : Real.exp (-i.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hpos i))
  obtain ⟨X, hX⟩ := b.exists_apply_eq_smul (a := fun i ↦ (Real.exp (-i.1) : ℂ)) zero_le_one
    fun i ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] using hle i
  have hcoord := b.inner_apply_of_apply_eq_smul hX
  have h0 : 0 ≤ X := b.nonneg_of_apply_eq_smul (fun i ↦ (Real.exp_pos _).le) hX
  have h1 : X ≤ 1 := b.le_one_of_apply_eq_smul hle hX
  have hinj : Function.Injective X := by
    refine (injective_iff_map_eq_zero X).mpr fun ξ hξ ↦ b.repr.map_eq_zero_iff.mp ?_
    ext i
    have h := hcoord i ξ
    rw [hξ, inner_zero_right, eq_comm, mul_eq_zero] at h
    simpa [b.repr_apply_apply] using h.resolve_left (by exact_mod_cast (Real.exp_pos _).ne')
  have hweight (a : ℝ) (ξ : K) (hξ : ξ ∈ coverWeightSpace V a) :
      X ξ = (Real.exp (-a) : ℂ) • ξ := by
    refine b.repr.injective ?_
    ext i
    rw [b.repr_apply_apply, b.repr_apply_apply, hcoord, inner_smul_right]
    by_cases hi : i.1 = a
    · rw [hi]
    · have h : ⟪b i, ξ⟫_ℂ = 0 :=
        orthogonalFamily_coverWeightSpace V hi ⟨b i, hb i⟩ ⟨ξ, hξ⟩
      rw [h, mul_zero, mul_zero]
  refine ⟨X, ⟨hweight, ?_, fun x ↦ b.ext_clm fun i ↦ ?_⟩, fun X' hX' ↦ b.ext_clm fun i ↦ ?_⟩
  · exact {
      nontrivial := hV.nontrivial
      family := hV.family
      localisable := hV.localisable
      irreducible := hV.irreducible
      map_add x y := by rw [rot_add, map_mul]
      continuous := hV.continuous_rot
      turn := (hV.rot_one hh).1
      covariant x I a ha := by simpa only [toMobius_rot] using hV.covariant (rot x) I a ha
      nonneg := h0
      le_one := h1
      injective := hinj
      extendedTraceNorm_rpow_ne_top t ht0 := by
        have hXt (i) : (X ^ t) (b i) = ((Real.exp (-i.1) ^ t : ℝ) : ℂ) • b i :=
          ContinuousLinearMap.rpow_apply_of_apply_eq_smul_of_nonneg h0 ht0.le (hX i)
        have hs : Summable fun i : Σ a : ℝ, Fin (Module.finrank ℂ (coverWeightSpace V a)) ↦
            Real.exp (-i.1) ^ t := by
          refine (summable_sigma_of_nonneg fun i ↦ by positivity).mpr
            ⟨fun a ↦ Summable.of_finite, (ht.summable t ht0).congr fun a ↦ ?_⟩
          rw [tsum_fintype]
          change _ = ∑ _ : Fin _, Real.exp (-a) ^ t
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Real.exp_mul]
          ring_nf
        refine ne_top_of_le_ne_top (b := ∑' i : Σ a : ℝ, Fin (Module.finrank ℂ
          (coverWeightSpace V a)), ‖((Real.exp (-i.1) ^ t : ℝ) : ℂ)‖ₑ) ?_ <|
          iSup_le fun n ↦ iSup_le fun e ↦ iSup_le fun f ↦ iSup_le fun he ↦ iSup_le fun hf ↦
            b.sum_eNorm_inner_apply_le hXt he hf
        simp_rw [← ofReal_norm, Complex.norm_real]
        exact hs.norm.tsum_ofReal_ne_top
      rotation_comp x := b.ext_clm fun i ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hX, hb i x, map_smul,
          map_smul, hX, hb i x, smul_comm] }
  · rw [hb i x, stripUnitary_apply_of_apply_eq_smul X h0 h1 hinj _ (Real.exp_pos _) _ (hX i),
      Real.log_exp]
    congr 2
    push_cast
    ring
  · rw [hX, hX'.1 _ _ (hb i)]

end LocalMobiusNet.IsMobiusSector

end CftAnyons
