/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UltralocalNet
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import CftAnyons.ForMathlib.FourierRealForm
import CftAnyons.ForMathlib.LpAeEqZero

/-!
# The localised one-particle vectors of the real fermion

A square integrable function `f` of the turn with `conj (f t) = exp (2 π i t) * f t` is a real
antiperiodic function `exp (π i t) * f t` in disguise. Its Fourier coefficients at `n` and `-n - 1`
are conjugate, so the coefficients at the natural numbers determine it. Up to a factor and a
conjugation they are the one-particle vector of `f` in `ℓ²(ℕ)`. The vectors of the functions that
vanish off a set of points of the circle form a closed real subspace.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace CftAnyons

/-- `x` is the one-particle vector of the function `f` of the turn: `exp (π i t) * f t` is real and
`x n` is `√2` times the conjugate of the Fourier coefficient of `f` at `n`.
`db: majorana-vector` -/
def IsMajoranaVector (f : TurnL2) (x : lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  (∀ᵐ t, starRingEnd ℂ (f t) = fourier (1 : ℤ) t * f t) ∧
    ∀ n : ℕ, x n = Real.sqrt 2 * starRingEnd ℂ (fourierCoeff f (n : ℤ))

private theorem isMajoranaVector_iff_fourierCoeff {f : TurnL2} {x : lp (fun _ : ℕ ↦ ℂ) 2} :
    IsMajoranaVector f x ↔ ∀ n : ℕ, fourierCoeff f (n : ℤ) = conj (x n) / √2 ∧
      fourierCoeff f (-n - 1 : ℤ) = x n / √2 := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hx (n : ℕ) : x n = √2 * conj (fourierCoeff f (n : ℤ)) ↔
      fourierCoeff f (n : ℤ) = conj (x n) / √2 := by
    rw [eq_div_iff h2, ← (starRingEnd ℂ).injective.eq_iff, map_mul, Complex.conj_ofReal,
      Complex.conj_conj, eq_comm, mul_comm]
  have hreal := (Lp.memLp f).haarAddCircle.conj_ae_eq_fourier_one_mul_iff
  rw [← AddCircle.volume_eq_haarAddCircle_one] at hreal
  rw [IsMajoranaVector, hreal]
  constructor
  · rintro ⟨h₁, h₂⟩ n
    have hn := (hx n).mp (h₂ n)
    exact ⟨hn, by rw [h₁, hn, map_div₀, Complex.conj_conj, Complex.conj_ofReal]⟩
  · refine fun h ↦ ⟨fun k ↦ ?_, fun n ↦ (hx n).mpr (h n).1⟩
    obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, k = n ∨ k = -n - 1 := by
      obtain n | n := k
      · exact ⟨n, .inl rfl⟩
      · exact ⟨n, .inr (by rw [Int.negSucc_eq]; ring)⟩
    · rw [(h n).1, (h n).2, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    · rw [show (-(-n - 1) - 1 : ℤ) = n by ring, (h n).1, (h n).2, map_div₀, Complex.conj_ofReal]

/-- The Fourier coefficient at `n : ℕ` of a function with the one-particle vector `x`.
`db: majorana-vector` -/
theorem IsMajoranaVector.fourierCoeff_natCast {f : TurnL2} {x : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsMajoranaVector f x) (n : ℕ) : fourierCoeff f (n : ℤ) = conj (x n) / √2 :=
  (isMajoranaVector_iff_fourierCoeff.mp h n).1

/-- The Fourier coefficient at `-n - 1` for `n : ℕ` of a function with the one-particle vector `x`.
`db: majorana-vector` -/
theorem IsMajoranaVector.fourierCoeff_neg_sub_one {f : TurnL2} {x : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsMajoranaVector f x) (n : ℕ) : fourierCoeff f (-n - 1 : ℤ) = x n / √2 :=
  (isMajoranaVector_iff_fourierCoeff.mp h n).2

/-- Every vector of `ℓ²(ℕ)` is the one-particle vector of exactly one function, which depends on it
by a real-linear isometry. `db: majorana-vector` -/
theorem exists_linearIsometry_isMajoranaVector_iff :
    ∃ ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2, ∀ f x, IsMajoranaVector f x ↔ ι x = f := by
  obtain ⟨b, hb⟩ := AddCircle.exists_hilbertBasis_repr_eq_fourierCoeff
  obtain ⟨c, hc⟩ := lp.exists_linearIsometry_nat_int
  refine ⟨⟨b.repr.symm.toLinearEquiv.toLinearMap.restrictScalars ℝ ∘ₗ c.toLinearMap,
    fun x ↦ (b.repr.symm.norm_map _).trans (c.norm_map x)⟩, fun f x ↦ ?_⟩
  change _ ↔ b.repr.symm (c x) = f
  rw [LinearIsometryEquiv.symm_apply_eq, isMajoranaVector_iff_fourierCoeff, lp.ext_iff,
    funext_iff]
  simp only [← hb, ← (hc x _).1, ← (hc x _).2]
  refine ⟨fun h k ↦ ?_, fun h n ↦ ⟨(h _).symm, (h _).symm⟩⟩
  obtain n | n := k
  · exact (h n).1.symm
  · rw [show Int.negSucc n = (-n - 1 : ℤ) by rw [Int.negSucc_eq]; ring]
    exact (h n).2.symm

/-- Every function `f` of the turn for which `exp (π i t) * f t` is real has a one-particle vector.
`db: majorana-vector` -/
theorem exists_isMajoranaVector {f : TurnL2}
    (h : ∀ᵐ t, starRingEnd ℂ (f t) = fourier (1 : ℤ) t * f t) : ∃ x, IsMajoranaVector f x := by
  obtain ⟨b, hb⟩ := AddCircle.exists_hilbertBasis_repr_eq_fourierCoeff
  have hsum := (lp.memℓp (b.repr f)).summable (by simp)
  have hmem : Memℓp (fun n : ℕ ↦ (√2 * conj (fourierCoeff f (n : ℤ)) : ℂ)) 2 := by
    have h₁ : Memℓp (fun n : ℕ ↦ conj (fourierCoeff f (n : ℤ))) 2 := memℓp_gen <| by
      simpa [Function.comp_def, hb] using hsum.comp_injective (Nat.cast_injective (R := ℤ))
    exact h₁.const_mul _
  exact ⟨⟨_, hmem⟩, h, fun _ ↦ rfl⟩

/-- The one-particle vectors of the functions of the turn that vanish almost everywhere off the set
`S` of points of the circle. `db: majorana-space` -/
noncomputable def majoranaSpace (S : Set (OnePoint ℝ)) :
    ClosedSubmodule ℝ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {x | ∃ f : TurnL2, (∀ᵐ t, circleTurnPoint_periodic.lift t ∉ S → f t = 0) ∧
    IsMajoranaVector f x}
  add_mem' := by
    obtain ⟨ι, hι⟩ := exists_linearIsometry_isMajoranaVector_iff
    simp only [hι]
    rintro x y ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩
    refine ⟨_, ?_, map_add ι x y⟩
    filter_upwards [hf, hg, Lp.coeFn_add (ι x) (ι y)] with t h₁ h₂ h ht
    rw [h, Pi.add_apply, h₁ ht, h₂ ht, add_zero]
  zero_mem' := by
    obtain ⟨ι, hι⟩ := exists_linearIsometry_isMajoranaVector_iff
    refine ⟨0, ?_, (hι _ _).mpr (map_zero ι)⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))] with t h _
    rw [h, Pi.zero_apply]
  smul_mem' := by
    obtain ⟨ι, hι⟩ := exists_linearIsometry_isMajoranaVector_iff
    simp only [hι]
    rintro r x ⟨_, hf, rfl⟩
    refine ⟨_, ?_, map_smul ι r x⟩
    filter_upwards [hf, Lp.coeFn_smul r (ι x)] with t h₁ h ht
    rw [h, Pi.smul_apply, h₁ ht, smul_zero]
  isClosed' := by
    obtain ⟨ι, hι⟩ := exists_linearIsometry_isMajoranaVector_iff
    simp only [hι, exists_eq_right']
    exact (Lp.isClosed_setOf_ae_mem_imp_eq_zero {t | circleTurnPoint_periodic.lift t ∉ S}).preimage
      ι.continuous

/-- Membership in the space of the localised one-particle vectors. `db: majorana-space` -/
theorem mem_majoranaSpace {S : Set (OnePoint ℝ)} {x : lp (fun _ : ℕ ↦ ℂ) 2} :
    x ∈ majoranaSpace S ↔ ∃ f : TurnL2,
      (∀ᵐ t, circleTurnPoint_periodic.lift t ∉ S → f t = 0) ∧ IsMajoranaVector f x :=
  Iff.rfl

/-- Membership in the space of the localised one-particle vectors, in terms of the function of a
vector. `db: majorana-space` -/
theorem mem_majoranaSpace_iff_ae {ι : lp (fun _ : ℕ ↦ ℂ) 2 → TurnL2}
    (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f) {S : Set (OnePoint ℝ)}
    {x : lp (fun _ : ℕ ↦ ℂ) 2} :
    x ∈ majoranaSpace S ↔ ∀ᵐ t, circleTurnPoint_periodic.lift t ∉ S → ι x t = 0 := by
  simp only [mem_majoranaSpace, hι, exists_eq_right']

/-- The point of the circle at a turn in `ℝ/ℤ` depends continuously on the turn.
`db: circle-turn-point` -/
theorem continuous_circleTurnPoint_lift :
    Continuous (circleTurnPoint_periodic.lift : AddCircle (1 : ℝ) → OnePoint ℝ) :=
  continuous_circleTurnPoint.quotient_lift _

/-- Different turns in `ℝ/ℤ` have different points of the circle. `db: circle-turn-point` -/
theorem circleTurnPoint_lift_injective :
    Function.Injective (circleTurnPoint_periodic.lift : AddCircle (1 : ℝ) → OnePoint ℝ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro s t h
  obtain ⟨a, ha, rfl⟩ := AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ Set.mem_univ s
  obtain ⟨b, hb, rfl⟩ := AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ Set.mem_univ t
  exact congrArg _ (circleTurnPoint_injOn_Ico 0 ha hb h)

/-- Almost no turn has its point in a given finite set. `db: circle-turn-point` -/
theorem ae_circleTurnPoint_lift_notMem {S : Set (OnePoint ℝ)} (hS : S.Finite) :
    ∀ᵐ t : AddCircle (1 : ℝ), circleTurnPoint_periodic.lift t ∉ S :=
  measure_eq_zero_iff_ae_notMem.mp
    ((hS.preimage circleTurnPoint_lift_injective.injOn).measure_zero volume)

end CftAnyons
