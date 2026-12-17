/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DGamma
public import CftAnyons.ForMathlib.ExteriorPowerMap
public import CftAnyons.ForMathlib.UnitaryIntertwining

import CftAnyons.ForMathlib.ExteriorPowerReorder
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Topology.Instances.Matrix

/-! # Second quantisation on exterior powers -/

@[expose] public noncomputable section

open exteriorPower Function Module NormedSpace
open scoped InnerProductSpace

namespace CftAnyons.Modes

variable {p r : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Second quantisation intertwines along the exterior power of an intertwining map.
`module: fock-dgamma.intertwine` -/
theorem extMap_comp_dGamma {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : ℕ) (S : M →ₗ[R] N) (x : M →ₗ[R] M) (y : N →ₗ[R] N)
    (h : S ∘ₗ x = y ∘ₗ S) :
    exteriorPower.map p S ∘ₗ dGamma p x = dGamma p y ∘ₗ exteriorPower.map p S := by
  refine semilinearMap_ext fun z ↦ ?_
  simp only [LinearMap.comp_apply, dGamma_ιMulti, map_sum, map_apply_ιMulti, comp_update]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun v ↦ ιMulti R p (update (S ∘ z) i v))
    (LinearMap.congr_fun h (z i))

private def create (r : ℕ) : E →ₗ[ℂ] (⋀[ℂ]^r E →ₗ[ℂ] ⋀[ℂ]^(r + 1) E) :=
  alternatingMapLinearEquiv.toLinearMap ∘ₗ (ιMulti ℂ (r + 1)).curryLeft

omit [FiniteDimensional ℂ E] in
private theorem create_ιMulti (v : E) (x : Fin r → E) :
    create r v (ιMulti ℂ r x) = ιMulti ℂ (r + 1) (Fin.cons v x) :=
  alternatingMapLinearEquiv_apply_ιMulti _ _

private theorem annihilate_ιMulti (v : E) (x : Fin (r + 1) → E) :
    (create r v).adjoint (ιMulti ℂ (r + 1) x) =
      ∑ i : Fin (r + 1), ((-1 : ℂ) ^ (i : ℕ) * ⟪v, x i⟫_ℂ) •
        ιMulti ℂ r (x ∘ i.succAbove) := by
  let z := ∑ i : Fin (r + 1), ((-1 : ℂ) ^ (i : ℕ) * ⟪v, x i⟫_ℂ) •
    ιMulti ℂ r (x ∘ i.succAbove)
  have he : (innerₛₗ ℂ).flip ((create r v).adjoint (ιMulti ℂ (r + 1) x)) =
      (innerₛₗ ℂ).flip z := by
    refine semilinearMap_ext fun y ↦ ?_
    simp only [LinearMap.flip_apply, innerₛₗ_apply_apply, LinearMap.adjoint_inner_right,
      create_ιMulti, inner_ιMulti_ιMulti_complex, z, inner_sum, inner_smul_right]
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  exact ext_inner_left ℂ fun w ↦ congr($he w)

omit [FiniteDimensional ℂ E] in
private theorem create_deleted (x : Fin (r + 1) → E) (i : Fin (r + 1)) (v : E) :
    ((-1 : ℂ) ^ (i : ℕ)) • create r v (ιMulti ℂ r (x ∘ i.succAbove)) =
      ιMulti ℂ (r + 1) (update x i v) := by
  rw [create_ιMulti]
  have hw : Fin.cons v (x ∘ i.succAbove) ∘ i.cycleRange = update x i v := by
    funext j
    by_cases h : j = i
    · simp [h]
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp
  rw [← hw, AlternatingMap.map_perm, Fin.sign_cycleRange]
  simp [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]

omit [FiniteDimensional ℂ F] in
private theorem sum_create_annihilate {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (S D : E →ₗ[ℂ] F) (A : E →ₗ[ℂ] E) (x : Fin (r + 1) → E) :
    (∑ k, create r (D (b k)) ∘ₗ exteriorPower.map r S ∘ₗ (create r (A (b k))).adjoint)
        (ιMulti ℂ (r + 1) x) =
      ∑ i, ιMulti ℂ (r + 1) (update (S ∘ x) i (D (A.adjoint (x i)))) := by
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, annihilate_ιMulti,
    map_sum, map_smul, map_apply_ιMulti]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_smul, ← Finset.smul_sum, ← LinearMap.adjoint_inner_right A]
  let L : F →ₗ[ℂ] ⋀[ℂ]^(r + 1) F :=
    LinearMap.applyₗ (ιMulti ℂ r ((S ∘ x) ∘ i.succAbove)) ∘ₗ create r
  change (-1 : ℂ) ^ (i : ℕ) • (∑ k, ⟪b k, A.adjoint (x i)⟫_ℂ • L (D (b k))) = _
  change (-1 : ℂ) ^ (i : ℕ) • (∑ k, ⟪b k, A.adjoint (x i)⟫_ℂ • (L ∘ₗ D) (b k)) = _
  simp_rw [← map_smul]
  rw [← map_sum, b.sum_repr']
  exact create_deleted (S ∘ x) i (D (A.adjoint (x i)))

private theorem dGamma_eq_sum_create_annihilate {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (h : E →ₗ[ℂ] E) :
    dGamma (r + 1) h = ∑ k, create r (h (b k)) ∘ₗ (create r (b k)).adjoint := by
  refine semilinearMap_ext fun x ↦ ?_
  simpa only [exteriorPower.map_id, LinearMap.id_comp, LinearMap.id_coe,
    Function.id_comp, LinearMap.adjoint_id, LinearMap.id_apply, dGamma_ιMulti] using
    (sum_create_annihilate (r := r) b LinearMap.id h LinearMap.id x).symm

/-- The adjoint of the second quantisation is the second quantisation of the adjoint.
`module: fock-dgamma.adjoint` -/
theorem adjoint_dGamma (p : ℕ) (h : E →ₗ[ℂ] E) :
    (dGamma p h).adjoint = dGamma p h.adjoint := by
  cases p with
  | zero => simp
  | succ r =>
    let b := stdOrthonormalBasis ℂ E
    rw [dGamma_eq_sum_create_annihilate b, map_sum]
    simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
    refine semilinearMap_ext fun x ↦ ?_
    simpa only [exteriorPower.map_id, LinearMap.id_comp, LinearMap.id_coe,
      Function.id_comp, LinearMap.id_apply, dGamma_ιMulti] using
      sum_create_annihilate (r := r) b LinearMap.id LinearMap.id h x

private theorem sum_norm_annihilate_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (w : ⋀[ℂ]^(r + 1) E) :
    ∑ k, ‖(create r (b k)).adjoint w‖ ^ 2 = (r + 1 : ℝ) * ‖w‖ ^ 2 := by
  have hd : dGamma (r + 1) (LinearMap.id : E →ₗ[ℂ] E) w = (r + 1 : ℂ) • w := by
    suffices h : dGamma (r + 1) (LinearMap.id : E →ₗ[ℂ] E) =
        (r + 1 : ℂ) • LinearMap.id from LinearMap.congr_fun h w
    refine semilinearMap_ext fun x ↦ ?_
    simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  have hi := congrArg (fun z ↦ ⟪w, z⟫_ℂ) hd
  rw [dGamma_eq_sum_create_annihilate b] at hi
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, inner_sum,
    LinearMap.id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K] at hi
  have hc : ∑ k, ⟪w, create r (b k) ((create r (b k)).adjoint w)⟫_ℂ =
      ∑ k, ((‖(create r (b k)).adjoint w‖ : ℂ) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← LinearMap.adjoint_inner_left (create r (b k)), inner_self_eq_norm_sq_to_K]
    rfl
  rw [hc] at hi
  have hh : ((∑ k, ‖(create r (b k)).adjoint w‖ ^ 2 : ℝ) : ℂ) =
      (((r + 1 : ℝ) * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact hi
  exact Complex.ofReal_injective hh

private theorem sum_norm_annihilate_comp_sq (D : E →ₗ[ℂ] F)
    (w : ⋀[ℂ]^(r + 1) F) (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) :
    ∑ k, ‖(create r (D (b k))).adjoint w‖ ^ 2 ≤
      ‖D.toContinuousLinearMap‖ ^ 2 * ((r + 1 : ℝ) * ‖w‖ ^ 2) := by
  let := FiniteDimensional.completeSpace ℂ E
  let := FiniteDimensional.completeSpace ℂ F
  let c := stdOrthonormalBasis ℂ (⋀[ℂ]^r F)
  let f := stdOrthonormalBasis ℂ F
  let L s := LinearMap.applyₗ (c s) ∘ₗ (create r : F →ₗ[ℂ] _)
  have h (v : F) (s) : ⟪c s, (create r v).adjoint w⟫_ℂ = ⟪v, (L s).adjoint w⟫_ℂ := by
    rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
    rfl
  have hp (A : E →ₗ[ℂ] F) :
      ∑ k, ‖(create r (A (b k))).adjoint w‖ ^ 2 = ∑ s, ‖A.adjoint ((L s).adjoint w)‖ ^ 2 := by
    simp_rw [← c.sum_sq_norm_inner_right ((create r (A (b _))).adjoint w),
      h, ← LinearMap.adjoint_inner_right A]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ b.sum_sq_norm_inner_right _
  have hf : ∑ s, ‖(L s).adjoint w‖ ^ 2 = (r + 1 : ℝ) * ‖w‖ ^ 2 := by
    simp_rw [← f.sum_sq_norm_inner_right ((L _).adjoint w), ← h]
    rw [Finset.sum_comm]
    simp_rw [c.sum_sq_norm_inner_right]
    exact sum_norm_annihilate_sq f w
  rw [hp, ← hf, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_pow]
  change ‖D.adjoint.toContinuousLinearMap _‖ ^ 2 ≤ _
  rw [LinearMap.adjoint_toContinuousLinearMap D,
    ← ContinuousLinearMap.adjoint.norm_map D.toContinuousLinearMap]
  gcongr
  exact (D.toContinuousLinearMap.adjoint).le_opNorm _

private theorem norm_sum_create_annihilate_le (S D : E →ₗ[ℂ] F)
    (hS : ‖S.toContinuousLinearMap‖ ≤ 1) :
    ‖(∑ k, create r (D ((stdOrthonormalBasis ℂ E) k)) ∘ₗ exteriorPower.map r S ∘ₗ
      (create r ((stdOrthonormalBasis ℂ E) k)).adjoint).toContinuousLinearMap‖ ≤
      (r + 1 : ℝ) * ‖D.toContinuousLinearMap‖ := by
  let b := stdOrthonormalBasis ℂ E
  let K := ∑ k, create r (D (b k)) ∘ₗ exteriorPower.map r S ∘ₗ (create r (b k)).adjoint
  have h (w : ⋀[ℂ]^(r + 1) E) (z : ⋀[ℂ]^(r + 1) F) :
      ‖⟪z, K w⟫_ℂ‖ ≤ (r + 1 : ℝ) * ‖D.toContinuousLinearMap‖ * ‖z‖ * ‖w‖ := by
    let a k := ‖(create r (D (b k))).adjoint z‖
    let c k := ‖(create r (b k)).adjoint w‖
    have hz : ∑ k, a k ^ 2 ≤ ‖D.toContinuousLinearMap‖ ^ 2 * ((r + 1 : ℝ) * ‖z‖ ^ 2) :=
      sum_norm_annihilate_comp_sq D z b
    have hw : ∑ k, c k ^ 2 = (r + 1 : ℝ) * ‖w‖ ^ 2 := sum_norm_annihilate_sq b w
    calc
      ‖⟪z, K w⟫_ℂ‖ ≤ ∑ k, a k * c k := by
        simp only [K, LinearMap.sum_apply, LinearMap.comp_apply, inner_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [← LinearMap.adjoint_inner_left (create r (D (b k)))]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        simpa only [one_mul, LinearMap.coe_toContinuousLinearMap', c] using
          (exteriorPower.map r S).toContinuousLinearMap.le_of_opNorm_le
            (norm_map_le_one hS) ((create r (b k)).adjoint w)
      _ ≤ Real.sqrt (∑ k, a k ^ 2) * Real.sqrt (∑ k, c k ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt (‖D.toContinuousLinearMap‖ ^ 2 * ((r + 1 : ℝ) * ‖z‖ ^ 2)) *
          Real.sqrt ((r + 1 : ℝ) * ‖w‖ ^ 2) := by
        rw [hw]
        gcongr
      _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (by positivity : 0 ≤ (r + 1 : ℝ)),
          Real.sqrt_mul (by positivity : 0 ≤ (r + 1 : ℝ))]
        simp only [Real.sqrt_sq (norm_nonneg _)]
        have hh := Real.sq_sqrt (by positivity : 0 ≤ (r + 1 : ℝ))
        linear_combination ‖D.toContinuousLinearMap‖ * ‖z‖ * ‖w‖ * hh
  refine ContinuousLinearMap.opNorm_le_bound K.toContinuousLinearMap (by positivity) fun w ↦ ?_
  change ‖K w‖ ≤ _
  by_cases hw : K w = 0
  · rw [hw, norm_zero]
    positivity
  have hw' := h w (K w)
  rw [inner_self_eq_norm_sq_to_K] at hw'
  change ‖((‖K w‖ : ℝ) : ℂ) ^ 2‖ ≤ _ at hw'
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hw'
  have hn := norm_pos_iff.mpr hw
  apply (mul_le_mul_iff_right₀ hn).mp
  convert hw' using 1 <;> ring

/-- The commutator with an exterior power of a contraction is bounded by the degree
times the one-body intertwining defect. `module: fock-dgamma.commutator_bound` -/
theorem norm_dGamma_extMap_sub_le (p : ℕ) (S : E →ₗ[ℂ] F)
    (hS : ‖S.toContinuousLinearMap‖ ≤ 1) (hN : E →ₗ[ℂ] E) (hM : F →ₗ[ℂ] F) :
    ‖(dGamma p hM ∘ₗ exteriorPower.map p S -
      exteriorPower.map p S ∘ₗ dGamma p hN).toContinuousLinearMap‖ ≤
      p * ‖(hM ∘ₗ S - S ∘ₗ hN).toContinuousLinearMap‖ := by
  cases p with
  | zero => simp
  | succ r =>
    let b := stdOrthonormalBasis ℂ E
    let D := hM ∘ₗ S - S ∘ₗ hN
    have he : dGamma (r + 1) hM ∘ₗ exteriorPower.map (r + 1) S -
        exteriorPower.map (r + 1) S ∘ₗ dGamma (r + 1) hN =
        ∑ k, create r (D (b k)) ∘ₗ exteriorPower.map r S ∘ₗ (create r (b k)).adjoint := by
      refine semilinearMap_ext fun x ↦ ?_
      have hsum := sum_create_annihilate b S D LinearMap.id x
      simp only [LinearMap.adjoint_id, LinearMap.id_apply] at hsum
      rw [hsum]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_apply_ιMulti, dGamma_ιMulti,
        map_sum, comp_update, ← Finset.sum_sub_distrib, D, Function.comp_apply,
        AlternatingMap.map_update_sub]
    rw [he]
    simpa only [Nat.cast_succ] using norm_sum_create_annihilate_le (r := r) S D hS

private def continuousWedge (p : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin p ↦ E) (⋀[ℂ]^p E) where
  toMultilinearMap := (ιMulti ℂ p).toMultilinearMap
  cont := by
    let b := (stdOrthonormalBasis ℂ E).toBasis
    let w := (b.exteriorPower p).equivFun.toContinuousLinearEquiv
    refine (w.symm.continuous.comp (f := fun x ↦ w (ιMulti ℂ p x)) ?_).congr ?_
    · apply continuous_pi
      intro J
      change Continuous (fun x ↦ (b.exteriorPower p).repr (ιMulti ℂ p x) J)
      simp only [basis_repr_ιMulti]
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      have hc := (b.coord (Set.powersetCard.ofFinEmbEquiv.symm J i)).continuous_of_finiteDimensional
      exact hc.comp (continuous_apply j)
    · intro x
      exact w.symm_apply_apply _

private theorem exp_neg_mul_exp' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (A : V →L[ℂ] V) :
    exp (-A) * exp A = 1 := by
  let : NormedAlgebra ℚ (V →L[ℂ] V) := .restrictScalars ℚ ℂ _
  rw [← exp_add_of_commute (Commute.refl A).neg_left, neg_add_cancel, exp_zero]

/-- The exponential of the second quantisation is the exterior power of the exponential.
`module: fock-dgamma.exp_dgamma` -/
theorem exp_dGamma (p : ℕ) (h : E →ₗ[ℂ] E) (t : ℂ) :
    exp (t • (dGamma p h).toContinuousLinearMap) =
      (exteriorPower.map p
        (exp (t • h.toContinuousLinearMap)).toLinearMap).toContinuousLinearMap := by
  let := FiniteDimensional.completeSpace ℂ E
  let H := h.toContinuousLinearMap
  let X := (dGamma p h).toContinuousLinearMap
  apply ContinuousLinearMap.coe_injective
  refine semilinearMap_ext fun x ↦ ?_
  let w (z : ℂ) := ιMulti ℂ p (fun i ↦ exp (z • H) (x i))
  have hw (z : ℂ) : HasDerivAt w (X (w z)) z := by
    have hd (i : Fin p) : HasDerivAt (fun z : ℂ ↦ exp (z • H) (x i))
        (H (exp (z • H) (x i))) z := by
      simpa using (hasDerivAt_exp_smul_const' H z).clm_apply (hasDerivAt_const z (x i))
    have hf := (HasFDerivAt.multilinear_comp (continuousWedge (E := E) p)
      (fun i ↦ (hd i).hasFDerivAt)).hasDerivAt
    convert hf using 1
    · rfl
    change dGamma p h (w z) = _
    simp only [w, dGamma_ιMulti, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousMultilinearMap.toContinuousLinearMap_apply]
    rfl
  let q (z : ℂ) := exp (z • -X) (w z)
  have hq (z : ℂ) : HasDerivAt q 0 z := by
    have hh := (hasDerivAt_exp_smul_const (-X) z).clm_apply (hw z)
    change HasDerivAt q ((exp (z • -X) * -X) (w z) + exp (z • -X) (X (w z))) z at hh
    rwa [mul_neg, neg_apply, mul_apply_eq_comp,
      neg_add_cancel] at hh
  have hc := is_const_of_deriv_eq_zero (fun z ↦ (hq z).differentiableAt) (fun z ↦ (hq z).deriv)
    t 0
  have hinv : exp (t • X) * exp (t • -X) = 1 := by
    simpa only [neg_neg, smul_neg] using exp_neg_mul_exp' (-(t • X))
  have hval := congrArg (fun u ↦ exp (t • X) u) hc
  change (exp (t • X) * exp (t • -X)) (w t) = exp (t • X) (q 0) at hval
  simp only [hinv, one_apply_eq_self, q, w, zero_smul, exp_zero] at hval
  change exp (t • X) (ιMulti ℂ p x) =
    exteriorPower.map p (exp (t • H)).toLinearMap (ιMulti ℂ p x)
  rw [map_apply_ιMulti]
  exact hval.symm

/-- The error in intertwining the two unitary groups is bounded by the one-body defect
times the exterior degree and the absolute elapsed time. `module: fock-dgamma.time_bound` -/
theorem norm_exp_dGamma_extMap_sub_le (p : ℕ) (S : E →ₗ[ℂ] F)
    (hS : ‖S.toContinuousLinearMap‖ ≤ 1) (hN : E →ₗ[ℂ] E) (hM : F →ₗ[ℂ] F)
    (hNsa : hN.adjoint = hN) (hMsa : hM.adjoint = hM) (t : ℝ) :
    ‖exp ((-(t : ℂ) * Complex.I) • (dGamma p hM).toContinuousLinearMap) ∘L
      (exteriorPower.map p S).toContinuousLinearMap -
      (exteriorPower.map p S).toContinuousLinearMap ∘L
        exp ((-(t : ℂ) * Complex.I) • (dGamma p hN).toContinuousLinearMap)‖ ≤
      |t| * p * ‖(hM ∘ₗ S - S ∘ₗ hN).toContinuousLinearMap‖ := by
  have hn : IsSelfAdjoint (dGamma p hN).toContinuousLinearMap :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr <|
      (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr (by
        change (dGamma p hN).adjoint = _
        rw [adjoint_dGamma, hNsa, LinearMap.coe_toContinuousLinearMap])
  have hm : IsSelfAdjoint (dGamma p hM).toContinuousLinearMap :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr <|
      (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr (by
        change (dGamma p hM).adjoint = _
        rw [adjoint_dGamma, hMsa, LinearMap.coe_toContinuousLinearMap])
  refine (ContinuousLinearMap.norm_exp_comp_sub_comp_exp_le _ _ _ hn hm t).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_dGamma_extMap_sub_le p S hS hN hM) (abs_nonneg _)

section Hop

open Set.powersetCard

/-- A rank-one hop vanishes when its source is empty or its distinct target is occupied.
It counts occupation for equal sites and changes an occupied site to an empty site with
the sign of the intervening occupied sites. `module: fock-dgamma.hop` -/
theorem dGamma_rankOne_wedge (n p : ℕ) (j k : Fin n) (J : Set.powersetCard (Fin n) p) :
    let b := EuclideanSpace.basisFun (Fin n) ℂ
    dGamma p (InnerProductSpace.rankOne ℂ (b k) (b j)).toLinearMap (b.toBasis.exteriorPower p J) =
      if hj : j ∈ J.1 then
        if j = k then b.toBasis.exteriorPower p J
        else if hk : k ∈ J.1 then 0
        else (-1 : ℂ) ^ (J.1.filter fun i ↦ min j k < i ∧ i < max j k).card •
          b.toBasis.exteriorPower p (Set.powersetCard.ofCard
            (s := insert k (J.1.erase j)) (by
              have hc : J.1.card = p := J.2
              rw [Finset.card_insert_of_notMem (fun h ↦ hk (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem hj]
              have hp := Finset.card_pos.mpr ⟨j, hj⟩
              omega))
      else 0 := by
  intro b
  simp only [exteriorPower.coe_basis, b.coe_toBasis, ιMulti_family, dGamma_ιMulti,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, Function.comp_apply,
    orthonormal_iff_ite.mp b.orthonormal]
  let e := ofFinEmbEquiv.symm J
  by_cases hj : j ∈ J.1
  · obtain ⟨i, hi⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem J j).mpr hj
    rw [dite_eq_left hj, Finset.sum_eq_single i]
    · rw [ite_eq_left hi.symm, one_smul]
      by_cases hjk : j = k
      · subst k
        rw [ite_eq_left rfl, ← hi]
        exact congrArg (ιMulti ℂ p) (update_eq_self i (b ∘ e))
      rw [ite_eq_right hjk]
      by_cases hk : k ∈ J.1
      · rw [dite_eq_left hk]
        obtain ⟨a, ha⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem J k).mpr hk
        rw [← ha]
        exact (ιMulti ℂ p).map_update_self (b ∘ e) (fun h ↦ hjk (hi.symm.trans (h ▸ ha)))
      · rw [dite_eq_right hk]
        let K : Set.powersetCard (Fin n) p := ofCard (s := insert k (J.1.erase j)) (by
          rw [Finset.card_insert_of_notMem (fun h ↦ hk (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hj]
          have hc : J.1.card = p := J.2
          have hp := Finset.card_pos.mpr ⟨j, hj⟩
          omega)
        have hK : K.1 = insert k (J.1.erase (e i)) := by
          change insert k (J.1.erase j) = _
          rw [show e i = j from hi]
        simpa only [hi, ιMulti_family, e] using ιMulti_update_ordered b J K i k hk hK
    · intro a _ ha
      rw [ite_eq_right (fun h ↦ ha (e.injective (h.symm.trans hi.symm))), zero_smul]
      exact (ιMulti ℂ p).map_update_zero _ _
    · simp
  · rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [ite_eq_right (fun h ↦ hj ((mem_range_ofFinEmbEquiv_symm_iff_mem J j).mp ⟨a, h.symm⟩)),
      zero_smul]
    exact (ιMulti ℂ p).map_update_zero _ _

/-- The case `j ∉ J` of `dGamma_rankOne_wedge`: a hop out of an empty site vanishes.
`module: fock-dgamma.hop` -/
theorem dGamma_rankOne_wedge_of_notMem (n p : ℕ) (j k : Fin n)
    (J : Set.powersetCard (Fin n) p) (hj : j ∉ J.1) :
    dGamma p (InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin n) ℂ k)
        (EuclideanSpace.basisFun (Fin n) ℂ j)).toLinearMap
      ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.exteriorPower p J) = 0 := by
  have h := dGamma_rankOne_wedge n p j k J
  simpa only [hj, dite_false] using h

/-- The case `j = k ∈ J` of `dGamma_rankOne_wedge`: the diagonal hop counts the
occupation of its site. `module: fock-dgamma.hop` -/
theorem dGamma_rankOne_wedge_self_of_mem (n p : ℕ) (j : Fin n)
    (J : Set.powersetCard (Fin n) p) (hj : j ∈ J.1) :
    dGamma p (InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin n) ℂ j)
        (EuclideanSpace.basisFun (Fin n) ℂ j)).toLinearMap
      ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.exteriorPower p J) =
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.exteriorPower p J := by
  have h := dGamma_rankOne_wedge n p j j J
  simpa only [hj, dite_true, ite_true] using h

/-- The case `j ∈ J`, `k ∈ J`, `j ≠ k` of `dGamma_rankOne_wedge`: a hop onto an
occupied site vanishes. `module: fock-dgamma.hop` -/
theorem dGamma_rankOne_wedge_of_mem_of_mem_of_ne (n p : ℕ) (j k : Fin n)
    (J : Set.powersetCard (Fin n) p) (hj : j ∈ J.1) (hk : k ∈ J.1) (hjk : j ≠ k) :
    dGamma p (InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin n) ℂ k)
        (EuclideanSpace.basisFun (Fin n) ℂ j)).toLinearMap
      ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.exteriorPower p J) = 0 := by
  have h := dGamma_rankOne_wedge n p j k J
  simpa only [hj, hk, hjk, dite_true, ite_false] using h

/-- The case `j ∈ J`, `k ∉ J` of `dGamma_rankOne_wedge`: a hop onto an empty site
moves the occupation from `j` to `k`, with one minus sign for each occupied site
strictly between them. `module: fock-dgamma.hop` -/
theorem dGamma_rankOne_wedge_of_mem_of_notMem (n p : ℕ) (j k : Fin n)
    (J : Set.powersetCard (Fin n) p) (hj : j ∈ J.1) (hk : k ∉ J.1) :
    ∃ J' : Set.powersetCard (Fin n) p, J'.1 = insert k (J.1.erase j) ∧
      dGamma p (InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin n) ℂ k)
          (EuclideanSpace.basisFun (Fin n) ℂ j)).toLinearMap
        ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.exteriorPower p J) =
      (-1 : ℂ) ^ (J.1.filter fun i ↦ min j k < i ∧ i < max j k).card •
        (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.exteriorPower p J' := by
  have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
  have h := dGamma_rankOne_wedge n p j k J
  simp only [hj, hk, hjk, dite_true, dite_false, ite_false] at h
  exact ⟨_, rfl, h⟩

end Hop

end CftAnyons.Modes
