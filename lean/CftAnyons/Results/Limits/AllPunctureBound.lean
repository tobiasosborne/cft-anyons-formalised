/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Results.Carrier.UnitCodeRing
public import CftAnyons.Results.Carrier.UnitCodeSector
public import CftAnyons.Results.Carrier.UnusedSector
public import CftAnyons.Results.Fusion.RingLocality
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! # A common lower bound on punctured rings -/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing
open scoped BigOperators DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

-- The interface includes decidable equality on the alphabet.
set_option linter.unusedDecidableInType false in
/-- The ring form is bounded below by the minimum of the word and unused-sector bounds.
`module: all-puncture-lower-bound.code` -/
theorem min_mul_norm_sq_le_re_inner {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary)
    (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v) {n M : ℕ}
    (h₁ : 1 + n = M) (H : RingSpace z a' X M →L[ℂ] RingSpace z a' X M)
    (t : (Fin M → ι) → (Fin M → ι) → ℂ) (lam μ : ℝ) :
    let P : ℤ → RingSpace z a' X M →L[ℂ] RingSpace z a' X M := fun j ↦
      ringOp a' (arcOp z X X' h₁ j (𝟙 _ - (∑ b, (v b)† ≫ v b) ▷ 𝟙_ C))
    let K : Submodule ℂ (RingSpace z a' X M) := ⨅ j,
      LinearMap.ker (P j : RingSpace z a' X M →ₗ[ℂ] RingSpace z a' X M)
    (∀ x ∈ K, H x ∈ K) → (∀ x ∈ Kᗮ, H x ∈ Kᗮ) →
    (∀ (f : z.1 ⟶ 𝟙_ C) (w : Fin M → ι),
      H (f ≫ unitWord v M w) = ∑ w', t w w' • (f ≫ unitWord v M w')) →
    (∀ u : (Fin M → ι) → ℂ,
      lam * ∑ w, ‖u w‖ ^ 2 ≤ (∑ w, ∑ w', t w w' * (starRingEnd ℂ (u w') * u w)).re) →
    (∀ x ∈ Kᗮ, μ * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re) →
    ∀ x, min lam μ * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  classical
  intro P K hK hKperp hH ht hμ x
  let R := RingSpace z a' X M
  let E := RingSpace z a' X 0
  let e := stdOrthonormalBasis ℂ E
  let W := Fin M → ι
  let I := Fin (Module.finrank ℂ E)
  let b (p : I × W) : R := e p.1 ≫ unitWord v M p.2
  have hb : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro p q
    change inner ℂ (b p) (b q) = _
    rw [ringSpace_inner]
    dsimp only [b]
    refine (traceForm_comp_unitWord z a' hv M (e p.1) (e q.1) p.2 q.2).trans ?_
    change (if p.2 = q.2 then inner ℂ (e p.1) (e q.1) else 0) = _
    rw [orthonormal_iff_ite.mp e.orthonormal]
    by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;> simp [Prod.ext_iff, h₁, h₂]
  have hspan : K ≤ Submodule.span ℂ (Set.range b) := by
    change (⨅ j, LinearMap.ker (P j : R →ₗ[ℂ] R)) ≤ _
    rw [(unitCode_sector z hz a' X X' hv h₁).2.2]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, w, rfl⟩
    let L : E →ₗ[ℂ] R := Linear.rightComp ℂ z.1 (unitWord v M w)
    have h := congrArg L (e.sum_repr (f : E))
    change L (∑ i, e.repr f i • e i) = f ≫ unitWord v M w at h
    have heq : (f ≫ unitWord v M w : R) = ∑ i, e.repr f i • b (i, w) := by
      rw [← h, map_sum]
      simp only [map_smul]
      rfl
    rw [heq]
    refine Submodule.sum_mem (Submodule.span ℂ (Set.range b)) fun i _ ↦ ?_
    apply Submodule.smul_mem (Submodule.span ℂ (Set.range b))
    exact Submodule.subset_span (Set.mem_range_self (i, w))
  have hcode (k : R) (hk : k ∈ K) : lam * ‖k‖ ^ 2 ≤ (⟪k, H k⟫_ℂ).re := by
    obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan hk)
    let d (p : I × W) : ℂ := ∑ w, t w p.2 * u (p.1, w)
    have hbH (i : I) (w : W) : H (b (i, w)) = ∑ w', t w w' • b (i, w') := hH (e i) w
    have hact : H (∑ p, u p • b p) = ∑ p, d p • b p := by
      simp only [map_sum, map_smul, Fintype.sum_prod_type, d, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hbH, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm (u _)]
      rfl
    have hnorm : ‖∑ p, u p • b p‖ ^ 2 = ∑ p, ‖u p‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hb.inner_sum]
      change (∑ p, (starRingEnd ℂ (u p)) * u p).re = _
      simp only [Complex.re_sum, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hnorm, hact, hb.inner_sum]
    simp only [Complex.re_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heq : (∑ w, (starRingEnd ℂ (u (i, w))) * d (i, w)) =
        ∑ w, ∑ w', t w w' * (starRingEnd ℂ (u (i, w')) * u (i, w)) := by
      simp only [d, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa only [← Complex.re_sum, ← Finset.mul_sum, heq] using ht (fun w ↦ u (i, w))
  let k := K.starProjection x
  let y := x - k
  have hk : k ∈ K := K.starProjection_apply_mem x
  have hy : y ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hky : ⟪k, y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hy k hk
  have hcross₁ : ⟪k, H y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp (hKperp y hy) k hk
  have hcross₂ : ⟪y, H k⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hy (H k) (hK k hk))
  have hx : k + y = x := add_sub_cancel _ _
  have hnorm : ‖k + y‖ ^ 2 = ‖k‖ ^ 2 + ‖y‖ ^ 2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hky
  rw [← hx, hnorm]
  simp only [map_add, inner_add_left, inner_add_right, hcross₁, hcross₂,
    add_zero, zero_add, Complex.add_re, mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hcode k hk))
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hμ y hy))

/-- A local dagger factorisation bounds the norm of the arc at every puncture.
`module: all-puncture-lower-bound.arc_norm` -/
theorem norm_ringOp_arcOp_le {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary)
    (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {k n M : ℕ} (h : k + n = M) (j : ℤ) (B g : tensorPow X k ⟶ tensorPow X k) (c : ℝ) (hc : 0 ≤ c)
    (hg : (c ^ 2 : ℂ) • 𝟙 _ - B ≫ B† = g ≫ g†) :
    ‖(ringOp a' (arcOp z X X' h j B) : RingSpace z a' X M →L[ℂ] RingSpace z a' X M)‖ ≤ c := by
  let A (S : tensorPow X k ⟶ tensorPow X k) :
      RingSpace z a' X M →L[ℂ] RingSpace z a' X M := ringOp a' (arcOp z X X' h j S)
  have hfact : (c ^ 2 : ℂ) • (1 : RingSpace z a' X M →L[ℂ] RingSpace z a' X M) =
      A B† * A B + A g† * A g := by
    have e : (c ^ 2 : ℂ) • 𝟙 _ = (B ≫ B†) + (g ≫ g†) := by
      exact ((sub_eq_iff_eq_add).mp hg).trans (add_comm _ _)
    simpa only [A, arcOp_add, arcOp_smul, arcOp_id, arcOp_comp, ringOp_add,
      ringOp_smul, ringOp_id, ringOp_comp] using congrArg A e
  have hadj (S : tensorPow X k ⟶ tensorPow X k) (x y : RingSpace z a' X M) :
      ⟪A S x, y⟫_ℂ = ⟪x, A S† y⟫_ℂ :=
    traceForm_arcOp z hz a' X X' h j S x y
  change ‖A B‖ ≤ c
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  have e := congrArg (fun U : RingSpace z a' X M →L[ℂ] RingSpace z a' X M ↦
    (⟪x, U x⟫_ℂ).re) hfact
  change (⟪x, (c ^ 2 : ℂ) • x⟫_ℂ).re =
    (⟪x, A B† (A B x) + A g† (A g x)⟫_ℂ).re at e
  rw [inner_smul_right, inner_add_right, ← hadj B, ← hadj g] at e
  simp only [Complex.add_re, inner_self_eq_norm_sq_to_K] at e
  change ((c : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2).re =
    ((‖A B x‖ : ℂ) ^ 2).re + ((‖A g x‖ : ℂ) ^ 2).re at e
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at e
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow, e]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem norm_exp_le_of_le_scalar {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a : A} (ha : IsSelfAdjoint a) {r : ℝ}
    (h : a ≤ algebraMap ℝ A r) : ‖NormedSpace.exp a‖ ≤ Real.exp r := by
  rw [← CFC.real_exp_eq_normedSpace_exp ha]
  refine norm_cfc_le (Real.exp_nonneg _) fun s hs ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact (le_algebraMap_iff_spectrum_le (p := IsSelfAdjoint) (r := r) (a := a) ha).mp h s hs

/-- A common lower bound on the puncture forms controls the heat norm.
`module: all-puncture-lower-bound.heat` -/
theorem norm_exp_neg_smul_le {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {Y : C} {n : ℕ}
    (T : naturalFamilyAlgebra C Y n) (hT : IsSelfAdjoint T) (m : ℝ)
    (hm : ∀ (p : Puncture C) (x : RingSpace p.obj.obj p.dual Y n),
      m * ‖x‖ ^ 2 ≤ (⟪x, block (T : PunctureSum C Y n →L[ℂ] PunctureSum C Y n) p p x⟫_ℂ).re)
    (t : ℝ) (ht : 0 ≤ t) : ‖NormedSpace.exp ((-t : ℂ) • T)‖ ≤ Real.exp (-(t * m)) := by
  classical
  let H := PunctureSum C Y n
  let S : H →L[ℂ] H := T
  have hS : IsSelfAdjoint S := congrArg Subtype.val hT
  have hsingle (p : Puncture C) (y : RingSpace p.obj.obj p.dual Y n) :
      S (lp.single 2 p y) = lp.single 2 p (block S p p y) := by
    apply lp.ext
    funext q
    by_cases h : q = p
    · subst q
      rw [lp.single_apply_self, block_apply]
    · rw [lp.single_apply_ne _ _ _ h, ← block_apply, T.property.1.1 q p h]
      rfl
  have hblock (x : H) (p : Puncture C) : S x p = block S p p (x p) := by
    apply ext_inner_right ℂ
    intro y
    have hs := ContinuousLinearMap.adjoint_inner_left S (lp.single 2 p y) x
    rw [← ContinuousLinearMap.star_eq_adjoint, hS.star_eq, hsingle,
      lp.inner_single_right, lp.inner_single_right] at hs
    have hb : (block S p p).adjoint = block S p p := by rw [← block_star, hS.star_eq]
    rw [← hb] at hs
    simpa only [ContinuousLinearMap.adjoint_inner_right] using hs
  have hform (x : H) : m * ‖x‖ ^ 2 ≤ (⟪x, S x⟫_ℂ).re := by
    have hx : Summable (fun p ↦ ‖x p‖ ^ 2) := by
      simpa using (lp.memℓp x).summable (show 0 < (2 : ENNReal).toReal by norm_num)
    have hnorm : ‖x‖ ^ 2 = ∑' p, ‖x p‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum (show 0 < (2 : ENNReal).toReal by norm_num) x
    have hi := lp.summable_inner (𝕜 := ℂ) x (S x)
    rw [hnorm, ← tsum_mul_left, lp.inner_eq_tsum]
    change _ ≤ Complex.reCLM (∑' p, ⟪x p, S x p⟫_ℂ)
    rw [Complex.reCLM.map_tsum hi]
    refine (hx.mul_left m).tsum_le_tsum (fun p ↦ ?_) (Complex.reCLM.summable hi)
    change m * ‖x p‖ ^ 2 ≤ (⟪x p, S x p⟫_ℂ).re
    rw [hblock]
    exact hm p (x p)
  let A : H →L[ℂ] H := (-t : ℂ) • S
  have hA : IsSelfAdjoint A := by
    apply IsSelfAdjoint.smul _ hS
    simp [isSelfAdjoint_iff]
  have hle : A ≤ algebraMap ℝ (H →L[ℂ] H) (-(t * m)) := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    have e : algebraMap ℝ (H →L[ℂ] H) (-(t * m)) =
        ((-(t * m) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
    rw [e]
    have hb : IsSelfAdjoint (((-(t * m) : ℝ) : ℂ) • (1 : H →L[ℂ] H)) :=
      (by simp [isSelfAdjoint_iff] : IsSelfAdjoint ((-(t * m) : ℝ) : ℂ)).smul (IsSelfAdjoint.one _)
    refine ⟨hb.sub hA, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
    change 0 ≤ (⟪x, (((-(t * m) : ℝ) : ℂ) • 1 - A) x⟫_ℂ).re
    simp only [A, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re, Complex.neg_im, neg_zero]
    have hnorm : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [hnorm]
    nlinarith [mul_le_mul_of_nonneg_left (hform x) ht]
  have hcalc := norm_exp_le_of_le_scalar hA hle
  change ‖((NormedSpace.exp ((-t : ℂ) • T) : naturalFamilyAlgebra C Y n) : H →L[ℂ] H)‖ ≤ _
  let inclusion := (naturalFamilyAlgebra C Y n).subtype
  change ‖inclusion (NormedSpace.exp ((-t : ℂ) • T))‖ ≤ _
  let +nondep : NormedAlgebra ℚ (naturalFamilyAlgebra C Y n) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (PunctureSum C Y n →L[ℂ] PunctureSum C Y n) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [NormedSpace.map_exp inclusion continuous_subtype_val]
  exact hcalc

-- The interface includes decidable equality on the alphabet.
set_option linter.unusedDecidableInType false in
/-- The sum of unused projections preserves both sectors and bounds the unused sector.
`module: all-puncture-lower-bound.penalty` -/
theorem unusedPenalty_hyps {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary)
    (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v) {n M : ℕ}
    (h₁ : 1 + n = M) :
    let P : ℤ → RingSpace z a' X M →L[ℂ] RingSpace z a' X M := fun j ↦
      ringOp a' (arcOp z X X' h₁ j (𝟙 _ - (∑ b, (v b)† ≫ v b) ▷ 𝟙_ C))
    let K : Submodule ℂ (RingSpace z a' X M) := ⨅ j,
      LinearMap.ker (P j : RingSpace z a' X M →ₗ[ℂ] RingSpace z a' X M)
    let H := ∑ j ∈ Finset.range M, P j
    (∀ x ∈ K, H x ∈ K) ∧ (∀ x ∈ Kᗮ, H x ∈ Kᗮ) ∧
      (∀ (f : z.1 ⟶ 𝟙_ C) (w : Fin M → ι), H (f ≫ unitWord v M w) = 0) ∧
      ∀ x ∈ Kᗮ, ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  classical
  intro P K H
  let R := RingSpace z a' X M
  obtain ⟨hP, hc, hspan⟩ := unitCode_sector z hz a' X X' hv h₁
  change (∀ j, IsStarProjection (P j)) at hP
  change (∀ i j, Commute (P i) (P j)) at hc
  change K = _ at hspan
  have hkill (x : R) (hx : x ∈ K) (j : ℤ) : P j x = 0 := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    exact hx j
  have hzero (x : R) (hx : x ∈ K) : H x = 0 := by
    simp [H, hkill x hx]
  have hperp (x : R) (hx : x ∈ Kᗮ) : H x ∈ Kᗮ := by
    refine (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ ?_
    simp only [H, sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← (hP j).isSelfAdjoint.adjoint_eq, ContinuousLinearMap.adjoint_inner_right,
      hkill y hy, inner_zero_left]
  refine ⟨fun x hx ↦ by rw [hzero x hx]; exact K.zero_mem, hperp, fun f w ↦ ?_, ?_⟩
  · apply hzero
    rw [hspan]
    exact Submodule.subset_span (R := ℂ) (M := R) (show (f ≫ unitWord v M w : R) ∈
      {x : R | ∃ (f : z.1 ⟶ 𝟙_ C) (w : Fin M → ι), x = f ≫ unitWord v M w} from ⟨f, w, rfl⟩)
  let Q (j : Fin M) := P (j.val : ℤ)
  let S : tensorPow X 1 ⟶ tensorPow X 1 := (𝟙 _ - ∑ b, (v b)† ≫ v b) ▷ 𝟙_ C
  have hS (j : ℤ) : P j = ringOp a' (arcOp z X X' h₁ j S) := by
    have e := ((tensoringRight C).obj (𝟙_ C)).map_sub
      (f := 𝟙 X) (g := ∑ b, (v b)† ≫ v b)
    rw [Functor.map_id] at e
    exact congrArg (fun T ↦ ringOp a' (arcOp z X X' h₁ j T)) e.symm
  have hcover (j : ℤ) : ∃ i : Fin M, P j = Q i := by
    let : NeZero M := ⟨by omega⟩
    let i : Fin M := ⟨(j : ZMod M).val, (j : ZMod M).val_lt⟩
    refine ⟨i, ?_⟩
    change P j = P (i.val : ℤ)
    rw [hS, hS]
    refine congrArg (ringOp a') (arcOp_eq_of_intCast_eq z hz a' X X' h₁ ?_ S)
    change (j : ZMod M) = ((↑(j : ZMod M).val : ℤ) : ZMod M)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hker : K = ⨅ j, LinearMap.ker (Q j : R →ₗ[ℂ] R) := by
    ext x
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact ⟨fun h j ↦ h j.val, fun h j ↦ by
      obtain ⟨i, hi⟩ := hcover j
      rw [hi]
      exact h i⟩
  have hsum : (∑ j, Q j) = H := Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ P j) M
  rw [hker, ← hsum]
  exact CftAnyons.le_re_inner_sum_of_commute Q (fun j ↦ hP j.val) (fun i j ↦ hc i.val j.val)

-- With an empty alphabet at the unit puncture, the unused sector contains a nonzero vector.
example {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (n : ℕ) :
    let p : Puncture C := .unit
    let v : Fin 0 → (𝟙_ C ⟶ 𝟙_ C) := fun b ↦ b.elim0
    let R := RingSpace p.obj.obj p.dual (𝟙_ C) (1 + n)
    let P (j : ℤ) : R →L[ℂ] R :=
      ringOp p.dual (arcOp p.obj.obj (𝟙_ C) (𝟙_ C) (rfl : 1 + n = 1 + n) j
        (𝟙 _ - (∑ b, (v b)† ≫ v b) ▷ 𝟙_ C))
    let K := ⨅ j, LinearMap.ker (P j : R →ₗ[ℂ] R)
    let H := ∑ j ∈ Finset.range (1 + n), P j
    ∃ x ∈ Kᗮ, x ≠ 0 ∧ ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  intro p v R P K H
  have hv : IsUnitCopies v := ⟨fun b ↦ b.elim0, fun b ↦ b.elim0⟩
  have hP (j : ℤ) : P j = 1 := by
    let A (T : tensorPow (𝟙_ C) 1 ⟶ tensorPow (𝟙_ C) 1) : R →L[ℂ] R :=
      ringOp p.dual (arcOp p.obj.obj (𝟙_ C) (𝟙_ C) (rfl : 1 + n = 1 + n) j T)
    have he : P j = A (𝟙 _ - 0) := by
      simp only [P, A, Fintype.sum_empty, MonoidalPreadditive.zero_whiskerRight]
      rfl
    rw [he, sub_zero]
    exact (congrArg (ringOp p.dual) (arcOp_id ..)).trans (ringOp_id p.dual)
  have hK : K = ⊥ := by
    simp [K, hP, show (1 : R →ₗ[ℂ] R) = LinearMap.id from rfl]
  let rec unitPower : (m : ℕ) → tensorPow (𝟙_ C) m ≅ 𝟙_ C
    | 0 => Iso.refl _
    | m + 1 => (λ_ (tensorPow (𝟙_ C) m)) ≪≫ unitPower m
  let e := unitPower (1 + n)
  let x : R := e.inv
  have hx : x ≠ 0 := by
    intro h
    have hxzero : e.inv = 0 := h
    exact id_ne_zero (𝟙_ C) (by rw [← e.inv_hom_id, hxzero, Limits.zero_comp])
  have hxK : x ∈ Kᗮ := by simp [hK]
  exact ⟨x, hxK, hx, (unusedPenalty_hyps p.obj.obj p.obj.property p.dual
    (𝟙_ C) (𝟙_ C) hv (rfl : 1 + n = 1 + n)).2.2.2 x hxK⟩

end CategoryTheory.Center
