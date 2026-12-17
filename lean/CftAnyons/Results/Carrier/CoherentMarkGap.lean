/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PlaneWave
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Positive
import CftAnyons.ForMathlib.FinRotate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # The coherent fixed line and gap of single-mark hopping -/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix Real
open ContinuousLinearMap Module.End

namespace CftAnyons.CoherentMark

private theorem root_gap {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ^ n = 1) (hz₁ : z ≠ 1) :
    16 / (n : ℝ) ^ 2 ≤ ‖1 - z‖ ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnorm : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn).1 (by
    simpa [norm_pow] using congrArg norm hz)
  have he : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I z
  have hpow : Complex.exp (((n : ℝ) * z.arg : ℝ) * Complex.I) = 1 := by
    push_cast
    rw [mul_assoc, Complex.exp_nat_mul, he, hz]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hpow
  have hkR : (n : ℝ) * z.arg = (k : ℝ) * (2 * π) := by
    simpa [Complex.mul_im] using congrArg Complex.im hk
  have hk₀ : k ≠ 0 := by
    intro h
    have ha : z.arg = 0 := by simpa [h, hnR.ne'] using hkR
    exact hz₁ (by simpa [ha] using he.symm)
  have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |k| from Int.one_le_abs hk₀)
  have hangle : 2 * π / (n : ℝ) ≤ |z.arg| := by
    apply (div_le_iff₀ hnR).2
    have habs := congrArg abs hkR
    rw [abs_mul, abs_of_pos hnR, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at habs
    rw [mul_comm |z.arg|, habs]
    nlinarith [Real.pi_pos]
  have hj := Real.mul_abs_le_abs_sin (x := z.arg / 2) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Complex.abs_arg_le_pi z])
  have hs : 2 / (n : ℝ) ≤ |Real.sin (z.arg / 2)| := by
    calc
      _ = 2 / π * (2 * π / (n : ℝ) / 2) := by field_simp
      _ ≤ 2 / π * |z.arg / 2| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
      _ ≤ _ := hj
  rw [norm_sub_rev, Complex.norm_sub_sq_eq_norm_sub_norm_sq_add, hnorm, norm_one,
    Complex.arg_one, sub_zero, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  calc
    _ = 4 * (2 / (n : ℝ)) ^ 2 := by ring
    _ ≤ 4 * |Real.sin (z.arg / 2)| ^ 2 := by gcongr
    _ = _ := by simp [sq_abs]

section Gap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

local instance : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

private theorem isPositive_of_eigenspaces {W : Module.End ℂ H} (hW : W.IsSemisimple)
    {D : H →L[ℂ] H} (hD : IsSelfAdjoint D)
    (he : ∀ z, ∃ d : ℝ, 0 ≤ d ∧ ∀ x ∈ W.eigenspace z, D x = d • x) :
    D.IsPositive := by
  have hS : ((D : H →ₗ[ℂ] H)).IsSymmetric :=
    (isSelfAdjoint_iff_isSymmetric.mp hD)
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  have hb (i) : D (b i) = μ i • b i := hS.apply_eigenvectorBasis rfl i
  have hμ (i) : 0 ≤ μ i := by
    by_contra! hneg
    -- A negative eigenvector is orthogonal to every eigenspace of the spanning family.
    have hx : b i ∈ (⨆ z, W.eigenspace z)ᗮ := by
      rw [← Submodule.iInf_orthogonal]
      refine (Submodule.mem_iInf _).mpr fun z ↦ (Submodule.mem_orthogonal _ (b i)).2 fun y hy ↦ ?_
      obtain ⟨d, hd, hdy⟩ := he z
      have hh := hS y (b i)
      change ⟪D y, b i⟫_ℂ = ⟪y, D (b i)⟫_ℂ at hh
      rw [hdy _ hy, hb, inner_smul_left_eq_smul, inner_smul_right_eq_smul, ← sub_eq_zero,
        ← sub_smul] at hh
      exact (smul_eq_zero.mp hh).resolve_left (by linarith)
    rw [hW.iSup_eigenspace_eq_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hx
    exact (b.orthonormal.ne_zero i) hx
  refine ⟨hS, fun x ↦ ?_⟩
  have hinner (i) : ⟪b i, D x⟫_ℂ = μ i • ⟪b i, x⟫_ℂ := by
    have hh := hS (b i) x
    change ⟪D (b i), x⟫_ℂ = ⟪b i, D x⟫_ℂ at hh
    rw [← hh, hb, inner_smul_left_eq_smul]
  change 0 ≤ Complex.re ⟪D x, x⟫_ℂ
  have hh := hS x x
  change ⟪D x, x⟫_ℂ = ⟪x, D x⟫_ℂ at hh
  rw [hh, ← b.sum_inner_mul_inner, Complex.re_sum]
  simp only [hinner, ← inner_conj_symm x, Algebra.smul_def]
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ ((starRingEnd ℂ) ⟪b i, x⟫_ℂ * ((μ i : ℂ) * ⟪b i, x⟫_ℂ)).re
  rw [← mul_assoc, mul_comm ((starRingEnd ℂ) _) (μ i : ℂ), mul_assoc, Complex.conj_mul']
  rw [← Complex.ofReal_pow]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    using mul_nonneg (hμ i) (sq_nonneg ‖⟪b i, x⟫_ℂ‖)

private theorem displacement_gap (n : ℕ) (hn : n ≠ 0) (W : H →L[ℂ] H)
    (hW : W ∈ unitary (H →L[ℂ] H)) (hWn : W ^ n = 1) :
    (16 / (n : ℝ) ^ 2) • (1 - (W - 1).ker.starProjection) ≤ star (W - 1) * (W - 1) := by
  let K := (W - 1).ker
  let D := star (W - 1) * (W - 1) - (16 / (n : ℝ) ^ 2) • (1 - K.starProjection)
  have hD : IsSelfAdjoint D := by
    refine (IsSelfAdjoint.star_mul_self _).sub ?_
    exact (show IsSelfAdjoint (16 / (n : ℝ) ^ 2) from rfl).smul
      ((IsSelfAdjoint.one _).sub (isSelfAdjoint_starProjection K))
  let L : Module.End ℂ H := W
  have hLn : L ^ n = 1 := by
    simpa [L] using congrArg (toLinearMapRingHom (R₁ := ℂ) (M₁ := H)) hWn
  have hss : L.IsSemisimple := by
    let P : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C 1
    have hp : P.Separable := Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast hn) one_ne_zero
    exact isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree (by simp [P, hLn])
  apply isPositive_of_eigenspaces hss hD
  intro z
  by_cases hz : z = 1
  · subst z
    refine ⟨0, le_rfl, fun x hx ↦ ?_⟩
    have hxK : x ∈ K := by
      simpa [K, sub_eq_zero] using (mem_eigenspace_iff.mp hx : W x = (1 : ℂ) • x)
    have hx₀ : (W - 1) x = 0 := LinearMap.mem_ker.mp hxK
    change D x = _
    simp only [D, sub_apply, mul_apply_eq_comp, hx₀, map_zero, smul_apply, one_apply_eq_self,
      Submodule.starProjection_eq_self_iff.mpr hxK, sub_self, smul_zero, zero_smul]
  · by_cases hbot : L.eigenspace z = ⊥
    · exact ⟨0, le_rfl, fun x hx ↦ by simp_all⟩
    have hzpow : z ^ n = 1 := by
      obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff _).mp hbot
      have hh := HasEigenvector.pow_apply ⟨hx, hx₀⟩ n
      rw [hLn, one_apply_eq_self] at hh
      have hzero : (z ^ n - 1) • x = 0 := by rw [sub_smul, one_smul, ← hh, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hx₀)
    refine ⟨‖1 - z‖ ^ 2 - 16 / (n : ℝ) ^ 2, sub_nonneg.mpr (root_gap hn hzpow hz), ?_⟩
    intro x hx
    have hxW : W x = z • x := mem_eigenspace_iff.mp hx
    have hxP : K.starProjection x = 0 := by
      apply (K.starProjection_apply_eq_zero_iff).mpr
      refine (K.mem_orthogonal x).2 fun y hy ↦ ?_
      have hyW : W y = y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
      have hh := W.inner_map_map_of_mem_unitary hW y x
      rw [hyW, hxW, inner_smul_right] at hh
      have hh' : (z - 1) * ⟪y, x⟫_ℂ = 0 := by rw [sub_mul, one_mul, hh, sub_self]
      exact (mul_eq_zero.mp hh').resolve_left (sub_ne_zero.mpr hz)
    have hxA : star W x = star z • x := by
      have hz₀ : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn).1 (by
        simpa [norm_pow] using congrArg norm hzpow)
      have hzz : star z * z = 1 := by simp [Complex.conj_mul', hz₀]
      have hh := congrArg (fun T : H →L[ℂ] H ↦ T x) (Unitary.star_mul_self_of_mem hW)
      change star W (W x) = x at hh
      rw [hxW, map_smul] at hh
      have he := congrArg (star z • ·) hh
      rw [smul_smul, hzz, one_smul] at he
      exact he
    have hprod : (star (W - 1) * (W - 1)) x = ‖1 - z‖ ^ 2 • x := by
      have h₁ : (W - 1) x = (z - 1) • x := by
        rw [sub_apply, one_apply_eq_self, hxW, sub_smul, one_smul]
      have h₂ : (star W - 1) x = (star z - 1) • x := by
        rw [sub_apply, one_apply_eq_self, hxA, sub_smul, one_smul]
      rw [star_sub, star_one, mul_apply_eq_comp, h₁, map_smul, h₂, smul_smul,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      congr 1
      change (z - 1) * (star z - 1) = Complex.ofReal (‖1 - z‖ ^ 2)
      rw [Complex.ofReal_pow, norm_sub_rev, ← Complex.conj_mul']
      simp only [map_sub, map_one, starRingEnd_apply]
      ring
    change D x = _
    simp only [D, sub_apply, hprod, smul_apply, one_apply_eq_self, hxP, sub_zero, sub_smul]

/-- The gap above the fixed space of a finite-order unitary, and the bottom-level equation.
`module: coherent-mark-gap.gap` -/
theorem finite_order_unitary_gap (n : ℕ) (hn : 1 ≤ n) (W : H →L[ℂ] H)
    (hW : W ∈ unitary (H →L[ℂ] H)) (hWn : W ^ n = 1) (Z : ℝ) (hZ : 1 ≤ Z) :
    (2 * (1 - Z⁻¹)) • 1 + (16 / (Z * (n : ℝ) ^ 2)) • (1 - (W - 1).ker.starProjection) ≤
        (2 : ℝ) • 1 - Z⁻¹ • (W + star W) ∧
      ∀ x, (((2 : ℝ) • 1 - Z⁻¹ • (W + star W)) x = (2 * (1 - Z⁻¹)) • x ↔ W x = x) := by
  have hZ₀ : 0 < Z := by linarith
  have hprod : star (W - 1) * (W - 1) = (2 : ℝ) • 1 - (W + star W) := by
    rw [star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one, Unitary.star_mul_self_of_mem hW,
      two_smul]
    abel
  have hshift :
      (2 : ℝ) • 1 - Z⁻¹ • (W + star W) =
        (2 * (1 - Z⁻¹)) • 1 + Z⁻¹ • (star (W - 1) * (W - 1)) := by
    rw [hprod, smul_sub, smul_smul, mul_sub, mul_one, sub_smul, mul_comm Z⁻¹ 2]
    abel
  rw [hshift]
  constructor
  · have hc : Z⁻¹ * (16 / (n : ℝ) ^ 2) = 16 / (Z * (n : ℝ) ^ 2) := by
      ring
    rw [le_def, add_sub_add_left_eq_sub, ← hc, ← smul_smul, ← smul_sub]
    have h := le_def.mp (displacement_gap n (by omega) W hW hWn)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact h.smul_of_nonneg
      (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hZ₀.le) : (0 : ℂ) ≤ (Z⁻¹ : ℝ))
  · intro x
    simp only [add_apply, smul_apply, one_apply_eq_self, add_eq_left, smul_eq_zero,
      inv_eq_zero, hZ₀.ne', false_or]
    change x ∈ (adjoint (W - 1) ∘L (W - 1)).ker ↔ W x = x
    rw [ker_adjoint_comp_self, LinearMap.mem_ker, coe_coe,
      sub_apply, one_apply_eq_self, sub_eq_zero]

end Gap

private theorem val_rotate_pow {n : ℕ} (a : ℕ) (j : Fin n) :
    ((finRotate n ^ a : Equiv.Perm (Fin n)) j : ℕ) = (j.val + a) % n := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod]
    rfl

/-- The phase-weighted twisted shift has order dividing the number of sites, and its fixed
space is the line of the geometric progression of site amplitudes.
`module: coherent-mark-gap.ground` -/
theorem twistedShift_coherent_ground (n : ℕ) [NeZero n] (p θ : ℂ)
    (hp : ‖p‖ = 1) (hphase : p ^ n * θ = 1) :
    let W := p • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (twistedShift n θ)
    W ∈ unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∧
      W ^ n = 1 ∧
      (W - 1).ker =
        Submodule.span ℂ {∑ j : Fin n, p ^ (j : ℕ) • EuclideanSpace.basisFun (Fin n) ℂ j} ∧
      ‖∑ j : Fin n, p ^ (j : ℕ) • EuclideanSpace.basisFun (Fin n) ℂ j‖ = √(n : ℝ) := by
  dsimp only
  let W := p • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (twistedShift n θ)
  let q (j : Fin n) := p ^ j.val
  let d (j : Fin n) := p * (if j = -1 then θ else 1)
  let v : EuclideanSpace ℂ (Fin n) := ∑ j : Fin n, q j • EuclideanSpace.basisFun (Fin n) ℂ j
  change W ∈ unitary _ ∧ W ^ n = 1 ∧ (W - 1).ker = Submodule.span ℂ {v} ∧ ‖v‖ = _
  have hp₀ : p ≠ 0 := by intro h; simp [h] at hp
  have hq₀ (j) : q j ≠ 0 := pow_ne_zero _ hp₀
  have hv (j : Fin n) : v j = q j := by
    simp [v, EuclideanSpace.basisFun_apply, Pi.single_apply, mul_ite]
  have hθ : ‖θ‖ = 1 := by simpa [norm_mul, norm_pow, hp] using congrArg norm hphase
  have hd (j) : ‖d j‖ = 1 := by by_cases hj : j = -1 <;> simp [d, hj, hp, hθ]
  have hq (j) : q (finRotate n j) = d j * q j := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    subst n
    have hlast : (-1 : Fin (m + 1)) = Fin.last m := Fin.ext Fin.coe_neg_one
    by_cases hj : j = Fin.last m
    · subst j
      simp only [q, d, hlast, finRotate_last, Fin.val_zero, pow_zero, Fin.val_last, ite_true,
        eq_self]
      calc
        1 = p ^ (m + 1) * θ := hphase.symm
        _ = p * θ * p ^ m := by rw [pow_succ]; ring
    · change p ^ (finRotate (m + 1) j).val = _
      rw [coe_finRotate_of_ne_last hj, pow_succ]
      simp [d, q, hlast, hj, mul_comm]
  have hstep (x : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
      (W x) (finRotate n j) = d j * x j := by
    change p * ((twistedShift n θ *ᵥ WithLp.ofLp x) (finRotate n j)) = _
    rw [twistedShift_mulVec_rotate, mul_assoc]
  -- Dividing each amplitude by its phase reduces the action to pure rotation.
  have hpow (a : ℕ) (x : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
      (W ^ a) x ((finRotate n ^ a : Equiv.Perm (Fin n)) j) =
        q ((finRotate n ^ a : Equiv.Perm (Fin n)) j) * (x j / q j) := by
    induction a with
    | zero => simp [mul_div_cancel₀, hq₀]
    | succ a ih =>
      simp only [pow_succ' W, pow_succ' (finRotate n), Equiv.Perm.mul_apply, mul_apply_eq_comp,
        hstep, ih, hq, mul_assoc]
  have hWn : W ^ n = 1 := by
    ext x j
    have hr : (finRotate n ^ n : Equiv.Perm (Fin n)) j = j := by
      apply Fin.ext
      rw [val_rotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    simpa [hr, mul_div_cancel₀, hq₀] using hpow n x j
  refine ⟨?_, hWn, ?_, ?_⟩
  · apply (IsUnit.of_pow_eq_one hWn (NeZero.ne n)).mem_unitary_of_star_mul_self
    apply W.norm_map_iff_adjoint_comp_self.mp
    intro x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (finRotate n) (fun j ↦ ‖W x j‖ ^ 2)]
    simp [hstep, hd]
  · ext x
    rw [LinearMap.mem_ker, coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero,
      Submodule.mem_span_singleton]
    constructor
    · intro hx
      have hfix (a : ℕ) : (W ^ a) x = x := by
        induction a with
        | zero => simp
        | succ a ih => rw [pow_succ', mul_apply_eq_comp, ih, hx]
      refine ⟨x 0, ?_⟩
      ext j
      have hj : (finRotate n ^ j.val : Equiv.Perm (Fin n)) 0 = j := by
        apply Fin.ext
        rw [val_rotate_pow, Fin.val_zero, zero_add, Nat.mod_eq_of_lt j.isLt]
      simpa [hfix, hj, q, hv, mul_comm] using (hpow j.val x 0).symm
    · rintro ⟨c, rfl⟩
      rw [map_smul]
      congr 1
      ext j
      obtain ⟨k, rfl⟩ := (finRotate n).surjective j
      rw [hstep, hv, hv, hq]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n),
      EuclideanSpace.norm_sq_eq]
    simp [hv, q, norm_pow, hp]

end CftAnyons.CoherentMark
