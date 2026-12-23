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
import CftAnyons.ForMathlib.ComplexLinearOfReal
import CftAnyons.ForMathlib.ContDiffAtPartialDeriv
import CftAnyons.ForMathlib.SqrtDerivBound
import CftAnyons.ForMathlib.UnitAddCircleDiffeoLiftBounds
import CftAnyons.Results.Nets.HilbertSchmidtAbsorption
import CftAnyons.Results.Nets.MobiusDiffeo
import CftAnyons.Results.Nets.OscillatoryFourier
import CftAnyons.Results.Nets.SpinorDiffeos.HalfDensity
import CftAnyons.Results.Nets.SpinorDiffeos.MobiusLinear
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The diffeomorphisms of the circle act on the one-particle space of the real fermion up to a sign

The lifts of the circle diffeomorphisms act on the one-particle vectors by real-linear isometries
(`exists_diffeoLift_representation`). The isometry `R g` of a diffeomorphism `g` is that of a chosen
lift. Two lifts of `g` differ by an integer, and their isometries differ by a sign.

The antilinear part of `R g` has matrix entries which are bounded by `C / (n + m + 1) ^ 2`, so it is
Hilbert–Schmidt. The constant depends only on bounds for the derivatives of the lift. For a smooth
family of diffeomorphisms this gives a common summable bound near a parameter `s₀`. The relative
isometry of `s₀` to itself is a sign, so its antilinear part vanishes, and the Hilbert–Schmidt sums
of the relative isometries tend to `0` by dominated convergence.

For a Möbius map all matrix entries of the antilinear part vanish, because they are Fourier
coefficients at negative integers of a function without negative frequencies
(`integral_sqrt_deriv_mul_exp_eq_zero`). So `R g` is complex linear.

`module: spinor-diffeos`
-/

@[expose] public section

open Filter Set Topology UnitAddCircle
open scoped ContDiff

namespace CftAnyons

/-- `R x + i R (i x)`, twice the antilinear part of `R` at `x`. -/
private noncomputable def antiPart (R : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  R x + Complex.I • R (Complex.I • x)

/-- The Hilbert–Schmidt sum of the antilinear part does not depend on the basis. -/
private theorem tsum_antiPart_eq (R : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2)
    {κ : Type*} (e : HilbertBasis κ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :
    ∑' i, ‖antiPart R (e i)‖ₑ ^ 2 = ∑' n, ‖antiPart R (ell2Basis ℕ n)‖ₑ ^ 2 := by
  unfold antiPart
  exact tsum_enorm_antilinear_eq e (ell2Basis ℕ) R.toLinearIsometry.toContinuousLinearMap

/-! ### The antilinear part of a lift is square summable -/

section lifts

variable {R : DiffeoLift →* (lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2)}
  (hentry : ∀ (φ : DiffeoLift) (n m : ℕ),
    (R φ (ell2Basis ℕ n) + Complex.I • R φ (Complex.I • ell2Basis ℕ n) :
      lp (fun _ : ℕ ↦ ℂ) 2) m =
      2 * ∫ t in (0 : ℝ)..1, (√(deriv φ.val t) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        ((n + 1 / 2 : ℝ) * t + (m + 1 / 2 : ℝ) * φ.val t)))
include hentry

/-- The antilinear parts of the lifts with given bounds for the derivatives have a common summable
bound on the standard basis. -/
private theorem exists_norm_sq_antiPart_le {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ β : ℕ → ℝ, Summable β ∧ ∀ φ : DiffeoLift, (∀ t, c < deriv φ.val t ∧ deriv φ.val t < M ∧
      |iteratedDeriv 2 φ.val t| < M ∧ |iteratedDeriv 3 φ.val t| < M) →
      ∀ n, ‖antiPart (R φ) (ell2Basis ℕ n)‖ ^ 2 ≤ β n := by
  obtain ⟨A, hA⟩ := exists_norm_deriv_sqrt_le hc M
  obtain ⟨C, hC⟩ := exists_norm_integral_mul_exp_le hc A M
  have hsum := summable_one_div_add_add_one_pow_four.mul_left ((2 * C) ^ 2)
  refine ⟨_, hsum.prod, fun φ hφ n ↦ ?_⟩
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hφ
  obtain ⟨ha, ha'⟩ := hA (deriv φ.val) ((φ.contDiff.of_le (by simp)).deriv' (n := 2))
    fun t ↦ ⟨(hφ t).1.le, (hφ t).2.1.le, (hφ t).2.2.1.le, (hφ t).2.2.2.le⟩
  have hle (m : ℕ) : ‖antiPart (R φ) (ell2Basis ℕ n) m‖ ^ 2 ≤
      (2 * C) ^ 2 * (1 / ((n + m + 1 : ℕ) : ℝ) ^ 4) := by
    have h := hC _ φ.val ha (φ.contDiff.of_le (by simp)) (fun t ↦ by simp only [φ.periodic_deriv t])
      φ.add_one ha' (fun t ↦ ⟨(hφ t).1.le, (hφ t).2.2.1.le, (hφ t).2.2.2.le⟩) (n + 1 / 2)
      (m + 1 / 2) (n + m + 1) (by positivity) (by positivity) (by positivity) (by push_cast; ring)
    rw [antiPart, hentry, norm_mul, Complex.norm_two, mul_pow]
    calc _ ≤ 2 ^ 2 * (C / ((n + m + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have hnorm := lp.hasSum_norm (p := 2) (by simp) (antiPart (R φ) (ell2Basis ℕ n))
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at hnorm
  exact hasSum_le hle hnorm (hsum.prod_factor n).hasSum

/-- The antilinear part of a lift is a Hilbert–Schmidt map. -/
private theorem tsum_antiPart_ne_top (φ : DiffeoLift) {κ : Type*}
    (e : HilbertBasis κ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :
    ∑' i, ‖antiPart (R φ) (e i)‖ₑ ^ 2 ≠ ⊤ := by
  obtain ⟨c, hc, M, hM⟩ := φ.exists_deriv_bounds
  obtain ⟨β, hβ, h⟩ := exists_norm_sq_antiPart_le hentry hc M
  rw [tsum_antiPart_eq, ← summable_norm_sq_iff_tsum_eNorm_sq_ne_top]
  exact hβ.of_nonneg_of_le (fun _ ↦ by positivity) (h φ hM)

/-- In a family of lifts, the Hilbert–Schmidt sums of the antilinear parts tend to zero at a
parameter where the antilinear part vanishes. -/
private theorem tendsto_tsum_antiPart {S : Type*} [TopologicalSpace S] {φ : S → DiffeoLift}
    (h : ∀ j, Continuous fun p : S × ℝ ↦ iteratedDeriv j (φ p.1).val p.2)
    (hc : ∀ x, Continuous fun s ↦ R (φ s) x) {s₀ : S} (h₀ : ∀ x, antiPart (R (φ s₀)) x = 0)
    {κ : Type*} (e : HilbertBasis κ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :
    Tendsto (fun s ↦ ∑' i, ‖antiPart (R (φ s)) (e i)‖ₑ ^ 2) (𝓝 s₀) (𝓝 0) := by
  simp only [tsum_antiPart_eq _ e]
  obtain ⟨c, hc₀, M, hM⟩ := (φ s₀).exists_deriv_bounds
  obtain ⟨β, hβ, hle⟩ := exists_norm_sq_antiPart_le hentry hc₀ M
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ n, ‖antiPart (R (φ s)) (ell2Basis ℕ n)‖ ^ 2 ≤ β n :=
    (DiffeoLift.eventually_deriv_bounds h hM).mono fun s hs ↦ hle _ hs
  have hlim (n : ℕ) :
      Tendsto (fun s ↦ ‖antiPart (R (φ s)) (ell2Basis ℕ n)‖ ^ 2) (𝓝 s₀) (𝓝 0) := by
    have hcont : Continuous fun s ↦ ‖antiPart (R (φ s)) (ell2Basis ℕ n)‖ ^ 2 :=
      (((hc _).add ((hc _).const_smul Complex.I)).norm.pow 2)
    simpa [h₀] using hcont.tendsto s₀
  have hreal := tendsto_tsum_of_dominated_convergence hβ hlim (hev.mono fun s hs n ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hs n)
  rw [tsum_zero] at hreal
  rw [← ENNReal.ofReal_zero]
  refine (ENNReal.tendsto_ofReal hreal).congr' (hev.mono fun s hs ↦ ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (hβ.of_nonneg_of_le (fun _ ↦ by positivity) hs)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- A lift of a Möbius map acts by a complex-linear map. -/
private theorem map_I_smul_of_mobius {g : circleDiffeoGroup} {φ : DiffeoLift}
    (hφ : ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (φ.val t))
    {m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ} (hm : ∀ p, g.val p = m • p)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : R φ (Complex.I • x) = Complex.I • R φ x := by
  obtain ⟨α, β, h, hαβ⟩ := exists_netCayley_mobius_smul m
  have ht (s : ℝ) : netCayley (circleTurnPoint s) = Circle.exp (2 * Real.pi * s) :=
    netCayley.apply_symm_apply _
  have hz (n : ℕ) : antiPart (R φ) (ell2Basis ℕ n) = 0 := by
    ext k
    rw [antiPart, hentry, integral_sqrt_deriv_mul_exp_eq_zero h (fun t ↦ ?_), mul_zero]
    · rfl
    · rw [← ht, ← ht, ← hφ, hm, hαβ]
  refine (ell2Basis ℕ).map_I_smul_of_basis (R φ).toLinearIsometry.toContinuousLinearMap
    (fun n ↦ ?_) x
  have h₁ := congrArg (Complex.I • ·) (hz n)
  simp only [antiPart, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at h₁
  exact (add_neg_eq_zero.mp h₁).symm

/-! ### Smooth families of diffeomorphisms -/

variable
  (hsign : ∀ (φ ψ : DiffeoLift) (k : ℤ), (∀ t, φ.val t = ψ.val t + k) →
    ∃ σ : ℤˣ, ∀ x, R φ x = σ • R ψ x)
  (hcont : ∀ {S : Type} [TopologicalSpace S] (φ : S → DiffeoLift),
    (Continuous fun p : S × ℝ ↦ (φ p.1).val p.2) →
    (Continuous fun p : S × ℝ ↦ deriv (φ p.1).val p.2) → ∀ x, Continuous fun s ↦ R (φ s) x)
include hsign hcont

/-- The isometries of chosen lifts of a smooth family of diffeomorphisms are strongly continuous up
to signs, and the antilinear parts of the relative isometries tend to zero. -/
private theorem family {φ : circleDiffeoGroup → DiffeoLift}
    (hφ : ∀ g t, g.val (circleTurnPoint t) = circleTurnPoint ((φ g).val t)) {n : ℕ}
    {S : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ → ℝ} {h : S → circleDiffeoGroup}
    (hF : ∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t))
    (hh : ∀ (s : S) (t : ℝ), (h s).val (circleTurnPoint t) = circleTurnPoint (F s t)) :
    (∃ σ : S → ℤˣ, ∀ x, Continuous fun s : S ↦ σ s • R (φ (h s)) x) ∧
      ∀ (κ : Type) (e : HilbertBasis κ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (s₀ : S),
        Tendsto (fun s : S ↦ ∑' i, ‖(R (φ (h s₀))).symm (R (φ (h s)) (e i)) +
          Complex.I • (R (φ (h s₀))).symm (R (φ (h s)) (Complex.I • e i))‖ₑ ^ 2) (𝓝 s₀) (𝓝 0) := by
  -- the given functions `F s` are lifts
  have hF' := continuous_iteratedDeriv_of_contDiffAt hF
  have hF₀ : Continuous fun p : S × ℝ ↦ F p.1 p.2 := by simpa only [iteratedDeriv_zero] using hF' 0
  have hlift (s : S) : ∃ ψ : DiffeoLift, ⇑ψ.val = F s := by
    obtain ⟨k, hk⟩ := exists_int_of_circleTurnPoint_comp_eq (hF₀.comp (.prodMk_right s))
      (φ (h s)).val.continuous fun t ↦ by
        rw [← hφ]
        exact (hh s t).symm
    refine ⟨.translation k * φ (h s), funext fun t ↦ ?_⟩
    rw [DiffeoLift.mul_apply, DiffeoLift.translation_apply]
    exact (hk t).symm
  choose ψ hψ using hlift
  have hσ (s : S) : ∃ σ : ℤˣ, ∀ x, R (ψ s) x = σ • R (φ (h s)) x := by
    obtain ⟨k, hk⟩ := exists_int_of_circleTurnPoint_comp_eq (ψ s).val.continuous
      (φ (h s)).val.continuous fun t ↦ by rw [← hφ, hψ, hh]
    exact hsign _ _ k hk
  choose σ hσ using hσ
  have hR : ∀ x, Continuous fun s ↦ R (ψ s) x := hcont ψ (by simpa only [hψ] using hF₀)
    (by simpa only [hψ, iteratedDeriv_one] using hF' 1)
  refine ⟨⟨σ, fun x ↦ by simpa only [hσ] using hR x⟩, fun κ e s₀ ↦ ?_⟩
  -- the relative lifts
  have hrel (s : S) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
      R ((φ (h s₀))⁻¹ * ψ s) x = σ s • (R (φ (h s₀))).symm (R (φ (h s)) x) := by
    rw [map_mul, map_inv, Units.smul_def, ← map_zsmul, ← Units.smul_def, ← hσ]
    rfl
  have hrel₀ (x : lp (fun _ : ℕ ↦ ℂ) 2) : antiPart (R ((φ (h s₀))⁻¹ * ψ s₀)) x = 0 := by
    have h₁ (y : lp (fun _ : ℕ ↦ ℂ) 2) : R ((φ (h s₀))⁻¹ * ψ s₀) y = σ s₀ • y := by
      rw [hrel, LinearIsometryEquiv.symm_apply_apply]
    rw [antiPart, h₁, h₁, smul_comm Complex.I (σ s₀), ← smul_add, smul_smul, Complex.I_mul_I,
      neg_one_smul, add_neg_cancel, smul_zero]
  have hlim := tendsto_tsum_antiPart hentry (φ := fun s ↦ (φ (h s₀))⁻¹ * ψ s) (s₀ := s₀) ?_ ?_
    hrel₀ e
  · refine hlim.congr fun s ↦ tsum_congr fun i ↦ ?_
    rw [antiPart, hrel, hrel, smul_comm Complex.I (σ s), ← smul_add]
    obtain hs | hs := Int.units_eq_one_or (σ s)
    · rw [hs, one_smul]
    · rw [hs, Units.neg_smul, one_smul, eNorm_neg]
  · intro j
    refine (continuous_iteratedDeriv_of_contDiffAt (F := fun s t ↦ ((φ (h s₀))⁻¹).val (F s t))
      (fun s hs t ↦ (((φ (h s₀))⁻¹).contDiff.contDiffAt).comp (s, t) (hF s hs t)) j).congr
      fun p ↦ ?_
    rw [← hψ]
    rfl
  · intro x
    simp only [map_mul]
    exact (R (φ (h s₀))⁻¹).continuous.comp (hR x)

end lifts

/-- **The diffeomorphisms of the circle act on the one-particle space of the real fermion** by
real-linear isometries `R g`, up to a sign. The action moves the localisation. If the support of `g`
lies in an arc, `R g` is a sign on the vectors localised in the complementary arc. The antilinear
part of `R g` is a Hilbert–Schmidt map. Along smooth families, `R` is strongly continuous up to
signs, and the Hilbert–Schmidt sums of the antilinear parts of the relative isometries tend to `0`.
If `g` is a Möbius map, `R g` is complex linear.
`module: spinor-diffeos.exists` -/
theorem exists_spinor_circleDiffeo :
    ∃ R : circleDiffeoGroup → (lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
    (∀ (g : circleDiffeoGroup) (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
      R g x ∈ majoranaSpace (g.val '' S) ↔ x ∈ majoranaSpace S) ∧
    (∀ g h : circleDiffeoGroup, ∃ σ : ℤˣ, ∀ x, R g (R h x) = σ • R (g * h) x) ∧
    (∀ (g : circleDiffeoGroup) (I : ProperArc), closure {p | g.val p ≠ p} ⊆ (I : Set (OnePoint ℝ)) →
      ∃ σ : ℤˣ, ∀ x ∈ majoranaSpace (I.compl : Set (OnePoint ℝ)), R g x = σ • x) ∧
    (∀ (g : circleDiffeoGroup) (ι : Type) (e : HilbertBasis ι ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
      Summable fun i ↦ ‖R g (e i) + Complex.I • R g (Complex.I • e i)‖ ^ 2) ∧
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ → ℝ) (h : S → circleDiffeoGroup),
      (∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t)) →
      (∀ (s : S) (t : ℝ), (h s).val (circleTurnPoint t) = circleTurnPoint (F s t)) →
      (∃ σ : S → ℤˣ, ∀ x, Continuous fun s : S ↦ σ s • R (h s) x) ∧
      ∀ (ι : Type) (e : HilbertBasis ι ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (s₀ : S),
        Tendsto (fun s : S ↦ ∑' i, ‖(R (h s₀)).symm (R (h s) (e i)) +
          Complex.I • (R (h s₀)).symm (R (h s) (Complex.I • e i))‖ₑ ^ 2) (𝓝 s₀) (𝓝 0)) ∧
    ∀ (g : circleDiffeoGroup) (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ),
      (∀ p, g.val p = m • p) → ∀ x, R g (Complex.I • x) = Complex.I • R g x := by
  obtain ⟨R, hg, hsign, hcont, hentry⟩ := exists_diffeoLift_representation
  choose φ hφ using exists_diffeoLift
  refine ⟨fun g ↦ R (φ g), fun g ↦ (hg g _ (hφ g)).1, fun g h ↦ ?_, fun g I hI ↦ ?_,
    fun g κ e ↦ summable_norm_sq_iff_tsum_eNorm_sq_ne_top.mpr (tsum_antiPart_ne_top hentry (φ g) e),
    fun n S F h hF hh ↦ family hentry hsign hcont hφ hF hh,
    fun g m ↦ map_I_smul_of_mobius hentry (hφ g)⟩
  · obtain ⟨k, hk⟩ := exists_int_of_circleTurnPoint_comp_eq (φ g * φ h).val.continuous
      (φ (g * h)).val.continuous fun t ↦ by
        rw [← hφ, DiffeoLift.mul_apply, ← hφ, ← hφ]
        rfl
    obtain ⟨σ, hσ⟩ := hsign _ _ k hk
    refine ⟨σ, fun x ↦ ?_⟩
    rw [← hσ, map_mul]
    rfl
  · refine (hg g _ (hφ g)).2 _ I.compl.isOpen I.compl.isConnected.isPreconnected fun p hp ↦ ?_
    by_contra hne
    exact disjoint_right.mp I.disjoint_compl hp (hI (subset_closure hne))

end CftAnyons
