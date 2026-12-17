/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HardcoreMove
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CftAnyons.Results.Modes.FockDGamma
import CftAnyons.Results.Modes.PlaneWaves
import CftAnyons.ForMathlib.EuclideanCoordinates
import CftAnyons.ForMathlib.FinRotate
import CftAnyons.ForMathlib.FinSquareSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The scalar hard-core hopping bound on a ring

The Lean proof takes the reverse hop from `fock-dgamma.adjoint`, whereas the Lamport proof
applies `fock-dgamma.hop` to the adjoint expansion. -/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix
open Complex exteriorPower Set.powersetCard

namespace CftAnyons.Carrier

private abbrev SiteSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

private noncomputable abbrev sites (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℂ

private noncomputable abbrev wedges (n k : ℕ) := (sites n).exteriorPowerComplex k

private def seam (k : ℕ) : ℂ := (-1) ^ (k - 1)

private def weight {n : ℕ} [NeZero n] (k : ℕ) (a : Fin n) : ℂ :=
  if a = -1 then seam k else 1

private def shift (n k : ℕ) [NeZero n] : SiteSpace n →ₗ[ℂ] SiteSpace n :=
  (twistedShift n (seam k)).toEuclideanLin

private def laplacian (n k : ℕ) [NeZero n] : SiteSpace n →ₗ[ℂ] SiteSpace n :=
  (2 : ℂ) • LinearMap.id - shift n k - (shift n k).adjoint

private theorem shift_eq_sum (n k : ℕ) [NeZero n] :
    shift n k = ∑ a, weight k a •
      (InnerProductSpace.rankOne ℂ (sites n (finRotate n a)) (sites n a)).toLinearMap := by
  apply (sites n).toBasis.ext
  intro a
  change shift n k (sites n a) = _
  have hs : shift n k (sites n a) = weight k a • sites n (finRotate n a) := by
    ext x
    obtain ⟨y, rfl⟩ := (finRotate n).surjective x
    change (twistedShift n (seam k) *ᵥ ⇑(sites n a)) (finRotate n y) = _
    rw [twistedShift_mulVec_rotate]
    change (if y = -1 then seam k else 1) * (sites n a) y =
      weight k a * (sites n (finRotate n a)) (finRotate n y)
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    by_cases h : y = a
    · subst y
      simp [weight]
    · simp [h]
  rw [hs]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply]
  have hi (j a : Fin n) : ⟪sites n j, sites n a⟫_ℂ = if j = a then 1 else 0 :=
    (orthonormal_iff_ite.mp (sites n).orthonormal) j a
  rw [Finset.sum_eq_single a]
  · change _ = weight k a • (⟪sites n a, sites n a⟫_ℂ • sites n (finRotate n a))
    rw [hi, ite_eq_left rfl, one_smul]
  · intro j _ hj
    change weight k j • (⟪sites n j, sites n a⟫_ℂ • sites n (finRotate n j)) = 0
    rw [hi, ite_eq_right hj, zero_smul, smul_zero]
  · simp

private theorem rotate_ne_self {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    a ≠ finRotate n a := by
  intro h
  have he := congrArg Fin.val h
  rw [val_finRotate] at he
  have ha := a.isLt
  by_cases hh : a.val + 1 = n
  · rw [hh, Nat.mod_self] at he
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at he
    omega

private theorem weight_mul_sign {n k : ℕ} [NeZero n] (A : Set.powersetCard (Fin n) k)
    (a : Fin n) (ha : a ∈ A.1) (hb : finRotate n a ∉ A.1) :
    weight k a *
      (-1 : ℂ) ^ (A.1.filter fun i ↦ min a (finRotate n a) < i ∧ i < max a (finRotate n a)).card
        = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hl : (-1 : Fin (n + 1)) = Fin.last n := by rw [← Fin.neg_last n, neg_neg]
  by_cases h : a = Fin.last n
  · subst a
    rw [weight, hl, ite_eq_left rfl, finRotate_last]
    have hfilter : (A.1.filter fun i ↦ min (Fin.last n) 0 < i ∧ i < max (Fin.last n) 0) =
        A.1.erase (Fin.last n) := by
      ext i
      rw [min_eq_right (Fin.zero_le _), max_eq_left (Fin.zero_le _),
        Finset.mem_filter, Finset.mem_erase]
      simp only [lt_iff_le_and_ne (a := i) (b := Fin.last n), Fin.le_last, true_and]
      rw [finRotate_last] at hb
      constructor
      · exact fun ⟨hi, _, hn⟩ ↦ ⟨hn, hi⟩
      · exact fun ⟨hn, hi⟩ ↦ ⟨hi, Fin.pos_iff_ne_zero.mpr (fun hz ↦ hb (hz ▸ hi)), hn⟩
    rw [hfilter, Finset.card_erase_of_mem ha, A.2, seam]
    rw [← mul_pow]
    simp
  · rw [weight, hl, ite_eq_right h]
    have hf : (A.1.filter fun i ↦ min a (finRotate (n + 1) a) < i ∧
        i < max a (finRotate (n + 1) a)) = ∅ := by
      have hr := coe_finRotate_of_ne_last h
      have har : a ≤ finRotate (n + 1) a := by
        change a.val ≤ (finRotate (n + 1) a).val
        omega
      refine Finset.filter_eq_empty_iff.mpr fun i _ ↦ ?_
      rw [min_eq_left har, max_eq_right har]
      intro hi
      have h₁ : a.val < i.val := hi.1
      have h₂ : i.val < (finRotate (n + 1) a).val := hi.2
      omega
    rw [hf, Finset.card_empty, pow_zero, one_mul]

private theorem dGamma_shift_wedge (n k : ℕ) [NeZero n] (hn : 2 ≤ n)
    (A : Set.powersetCard (Fin n) k) :
    dGamma k (shift n k) (wedges n k A) =
      ∑ a : Fin n, if h : a ∈ A.1 ∧ finRotate n a ∉ A.1 then
        wedges n k (HardcoreMove.target (⟨(A, a), h⟩ : HardcoreMove n k)) else 0 := by
  rw [shift_eq_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply]
  have hw (A) : wedges n k A = (sites n).toBasis.exteriorPower k A := by
    rw [← OrthonormalBasis.toBasis_exteriorPowerComplex, OrthonormalBasis.coe_toBasis]
  simp only [hw]
  by_cases ha : a ∈ A.1
  · by_cases hb : finRotate n a ∈ A.1
    · rw [dite_eq_right (fun h ↦ h.2 hb),
        Modes.dGamma_rankOne_wedge_of_mem_of_mem_of_ne n k _ _ A ha hb (rotate_ne_self hn a),
        smul_zero]
    · rw [dite_eq_left ⟨ha, hb⟩]
      obtain ⟨B, hB, he⟩ :=
        Modes.dGamma_rankOne_wedge_of_mem_of_notMem n k _ _ A ha hb
      have htarget : B = HardcoreMove.target (⟨(A, a), ha, hb⟩ : HardcoreMove n k) :=
        Subtype.ext hB
      rw [he, htarget, smul_smul, weight_mul_sign A a ha hb, one_smul]
  · rw [dite_eq_right (fun h ↦ ha h.1),
      Modes.dGamma_rankOne_wedge_of_notMem n k _ _ A ha, smul_zero]

private theorem dGamma_laplacian_form (n k : ℕ) [NeZero n] (hn : 2 ≤ n)
    (x : ⋀[ℂ]^k (SiteSpace n)) :
    (⟪x, dGamma k (laplacian n k) x⟫_ℂ).re =
      2 * k * ‖x‖ ^ 2 - 2 * ∑ m : HardcoreMove n k,
        (conj ⟪wedges n k m.target, x⟫_ℂ * ⟪wedges n k m.source, x⟫_ℂ).re := by
  have hid : dGamma k (LinearMap.id : SiteSpace n →ₗ[ℂ] SiteSpace n) =
      (k : ℂ) • LinearMap.id := by
    refine exteriorPower.semilinearMap_ext fun y ↦ ?_
    simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  have hhop : (⟪x, dGamma k (shift n k) x⟫_ℂ).re =
      ∑ m : HardcoreMove n k,
        (conj ⟪wedges n k m.target, x⟫_ℂ * ⟪wedges n k m.source, x⟫_ℂ).re := by
    nth_rw 2 [← (wedges n k).sum_repr' x]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right,
      dGamma_shift_wedge n k hn,
      ← Complex.reCLM_apply, Finset.mul_sum]
    let f (p : Set.powersetCard (Fin n) k × Fin n)
        (hp : p.2 ∈ p.1.1 ∧ finRotate n p.2 ∉ p.1.1) :=
      Complex.reCLM (conj ⟪wedges n k (HardcoreMove.target ⟨p, hp⟩), x⟫_ℂ *
        ⟪wedges n k p.1, x⟫_ℂ)
    calc
      _ = ∑ A, ∑ a, if hp : a ∈ A.1 ∧ finRotate n a ∉ A.1 then f (A, a) hp else 0 := by
        refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        split
        · dsimp [f]
          rw [inner_conj_symm, mul_comm]
        · simp
      _ = _ := by
        rw [← Fintype.sum_prod_type
          (fun p ↦ if hp : p.2 ∈ p.1.1 ∧ finRotate n p.2 ∉ p.1.1 then f p hp else 0),
          Finset.sum_dite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_equiv
          { toFun := fun m ↦ ⟨m.1, (Finset.mem_filter.mp m.2).2⟩
            invFun := fun m ↦ ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
          (fun _ ↦ by simp only [Finset.mem_univ]) (fun _ _ ↦ rfl)
  have hadj : (⟪x, dGamma k (shift n k).adjoint x⟫_ℂ).re =
      (⟪x, dGamma k (shift n k) x⟫_ℂ).re := by
    rw [← Modes.adjoint_dGamma, LinearMap.adjoint_inner_right, ← inner_conj_symm x]
    rfl
  simp only [laplacian, map_sub, map_smul, hid, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    Complex.sub_re, hadj, hhop]
  norm_num [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.mul_re]
  ring

private def label (n k : ℕ) (i : Fin n) : ℝ :=
  (-(↑(n / 2) : ℝ) + ↑((k - 1) % 2) / 2) + (i : ℕ)

private theorem abs_label_le (n k : ℕ) (i : Fin n) : |label n k i| ≤ (n : ℝ) / 2 := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h₁ : 2 * (↑(n / 2) : ℝ) ≤ n := by exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
  have h₂ : (n : ℝ) ≤ 2 * (↑(n / 2) : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have hp : (↑((k - 1) % 2) : ℝ) ≤ 1 := by exact_mod_cast (show (k - 1) % 2 ≤ 1 by omega)
  have ha : 0 ≤ (↑((k - 1) % 2) : ℝ) := by positivity
  have hz : 0 ≤ ((i : ℕ) : ℝ) := by positivity
  rw [abs_le]
  unfold label
  constructor <;> linarith

private theorem exp_label (n k : ℕ) (i : Fin n) :
    exp (-2 * Real.pi * I * label n k i) = seam k := by
  have ha : (-2 * Real.pi * I * label n k i : ℂ) =
      (↑(n / 2) - ↑(i : ℕ)) * (2 * Real.pi * I) + ↑((k - 1) % 2) * (-(Real.pi * I)) := by
    unfold label
    push_cast
    ring
  have hb : ((↑(n / 2) : ℂ) - ↑(i : ℕ)) = (↑((↑(n / 2) : ℤ) - ↑(i : ℕ)) : ℂ) := by
    push_cast
    rfl
  rw [ha, hb, exp_add, exp_int_mul_two_pi_mul_I, one_mul, exp_nat_mul,
    exp_neg, exp_pi_mul_I, inv_neg, inv_one, seam]
  exact (neg_one_pow_eq_pow_mod_two (k - 1)).symm

private def energy (n : ℕ) (j : ℝ) : ℝ := 4 * Real.sin (Real.pi * j / n) ^ 2

private theorem laplacian_planeWave (n k : ℕ) [NeZero n] (i : Fin n) :
    laplacian n k (planeWaveVec n (label n k i)) =
      (energy n (label n k i) : ℂ) • planeWaveVec n (label n k i) := by
  have h := Modes.laplacian_mulVec_planeWave n (label n k i)
  rw [exp_label] at h
  have hn : (n : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne n)
  have hc : ((n : ℂ) ^ 2) • (energy n (label n k i) : ℂ) =
      ((4 * n ^ 2 * Real.sin (Real.pi * label n k i / n) ^ 2 : ℝ) : ℂ) := by
    unfold energy
    push_cast
    ring
  rw [Matrix.smul_mulVec, ← hc, smul_assoc] at h
  have hv := congrArg (WithLp.toLp 2) ((smul_right_injective _ hn) h)
  change ((2 : ℕ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
    twistedShift n (seam k) - (twistedShift n (seam k))ᴴ).toEuclideanLin
      (planeWaveVec n (label n k i)) = _ at hv
  have hu : (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact congrArg (WithLp.toLp 2) (Matrix.one_mulVec (⇑x))
  rw [two_nsmul, map_sub, map_sub, map_add, hu, ← two_smul ℂ,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hv
  exact hv

private theorem sq_le_energy (n : ℕ) [NeZero n] (j : ℝ) (hj : |j| ≤ (n : ℝ) / 2) :
    16 / (n : ℝ) ^ 2 * j ^ 2 ≤ energy n j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hx : |Real.pi * j / n| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn, div_le_iff₀ hn]
    nlinarith only [mul_le_mul_of_nonneg_left hj Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hx
  have hh : (2 / Real.pi * |Real.pi * j / n|) ^ 2 ≤ |Real.sin (Real.pi * j / n)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hs _
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn,
    show 2 / Real.pi * (Real.pi * |j| / n) = 2 * |j| / n by
      field_simp [Real.pi_ne_zero],
    div_pow, mul_pow, sq_abs, sq_abs] at hh
  unfold energy
  linarith only [hh, show 16 / (n : ℝ) ^ 2 * j ^ 2 = 4 * (2 ^ 2 * j ^ 2 / (n : ℝ) ^ 2) by ring]

private theorem sum_energy_ge (n k : ℕ) [NeZero n] (e : Fin k ↪o Fin n) :
    (4 * k * (k ^ 2 - 1) / (3 * n ^ 2) : ℝ) ≤ ∑ i, energy n (label n k (e i)) := by
  have hm : Monotone (fun i : Fin k ↦ ((e i : ℕ) : ℤ) - (i : ℕ)) := by
    cases k with
    | zero => intro i; exact Fin.elim0 i
    | succ k =>
      rw [Fin.monotone_iff_le_succ]
      intro i
      have hh := e.strictMono (Fin.castSucc_lt_succ (i := i))
      change (e i.castSucc).val < (e i.succ).val at hh
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      omega
  have hs := Fin.sum_sq_lower_bound (fun i ↦ label n k (e i)) (by
    intro i j hij
    have hh := hm hij
    have hcast : ((e i : ℕ) : ℝ) - (i : ℕ) ≤ ((e j : ℕ) : ℝ) - (j : ℕ) := by
      exact_mod_cast hh
    unfold label
    linarith)
  calc
    _ = (16 / (n : ℝ) ^ 2) * (k * (k ^ 2 - 1) / 12) := by ring
    _ ≤ (16 / (n : ℝ) ^ 2) * ∑ i, label n k (e i) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ sq_le_energy n _ (abs_label_le n k (e i))

private theorem spectral_bound (n k : ℕ) [NeZero n] (x : ⋀[ℂ]^k (SiteSpace n)) :
    (4 * k * (k ^ 2 - 1) / (3 * n ^ 2) : ℝ) * ‖x‖ ^ 2 ≤
      (⟪x, dGamma k (laplacian n k) x⟫_ℂ).re := by
  obtain ⟨b, hb⟩ :=
    (Modes.orthonormal_planeWave n (-(↑(n / 2) : ℝ) + ↑((k - 1) % 2) / 2)).1
  let w := b.exteriorPowerComplex k
  let l (A : Set.powersetCard (Fin n) k) :=
    ∑ i, energy n (label n k (ofFinEmbEquiv.symm A i))
  have he (A) : dGamma k (laplacian n k) (w A) = (l A : ℂ) • w A := by
    simp only [w, OrthonormalBasis.coe_exteriorPowerComplex, ιMulti_family, l, Complex.ofReal_sum]
    exact dGamma_ιMulti_of_smul (fun i ↦ by
      simp only [Function.comp_apply, hb]
      exact laplacian_planeWave n k (ofFinEmbEquiv.symm A i))
  have hform : (⟪x, dGamma k (laplacian n k) x⟫_ℂ).re =
      ∑ A, l A * ‖⟪w A, x⟫_ℂ‖ ^ 2 := by
    nth_rw 2 [← w.sum_repr' x]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, he, ← Complex.reCLM_apply]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← inner_conj_symm x (w A), Complex.reCLM_apply, mul_left_comm, Complex.mul_conj]
    rw [Complex.normSq_eq_norm_sq]
    change ((l A : ℂ) * (((‖⟪w A, x⟫_ℂ‖ ^ 2 : ℝ)) : ℂ)).re = _
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hform, ← w.sum_sq_norm_inner_right x, Finset.mul_sum]
  exact Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_right
    (sum_energy_ge n k (ofFinEmbEquiv.symm A)) (sq_nonneg _)

/-- The hard-core hopping form on a ring is bounded below by the sum-of-squares estimate
for the occupied plane-wave modes. `module: hardcore-ring-bound.bound` -/
theorem hardcore_ring_bound (n k : ℕ) (hn : 2 ≤ n) (ψ : Set.powersetCard (Fin n) k → ℂ) :
    (4 * k * (k ^ 2 - 1) / (3 * n ^ 2) : ℝ) * ∑ A, ‖ψ A‖ ^ 2 ≤
      2 * k * ∑ A, ‖ψ A‖ ^ 2 - 2 * ∑ m : HardcoreMove n k,
        (conj (ψ m.target) * ψ m.source).re := by
  let : NeZero n := ⟨by omega⟩
  let x := (wedges n k).repr.symm (WithLp.toLp 2 ψ)
  have hx (A) : ⟪wedges n k A, x⟫_ℂ = ψ A := by
    rw [← OrthonormalBasis.repr_apply_apply]
    exact congrFun (congrArg WithLp.ofLp ((wedges n k).repr.apply_symm_apply _)) A
  have hnrm : ‖x‖ ^ 2 = ∑ A, ‖ψ A‖ ^ 2 := by
    rw [← (wedges n k).sum_sq_norm_inner_right x]
    simp only [hx]
  simpa only [dGamma_laplacian_form n k hn, hnrm, hx] using spectral_bound n k x

end CftAnyons.Carrier
