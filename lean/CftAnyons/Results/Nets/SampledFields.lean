/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaRing
import CftAnyons.ForMathlib.AddCircleRiemannSum
import CftAnyons.ForMathlib.FourierRealForm
import CftAnyons.ForMathlib.LpContinuousVanishing
import CftAnyons.ForMathlib.SeqMemTendsto
import CftAnyons.ForMathlib.TendstoOfNormOfDenseSpan
import CftAnyons.Results.Fermion.MajoranaRing
import CftAnyons.Results.Nets.MajoranaOneParticle

/-!
# Sampled functions on the critical Majorana ring

Every one-particle vector of two branches that is localised in a proper arc is a limit of vectors of
the rings with `4 r` sites that are real combinations of the sites in the same arc.

A vector of the space of the arc `I` is a pair of functions `φ` on `ℝ/ℤ` with
`conj (φ t) = exp (2 π i t) * φ t` that vanish off `I`. Continuous functions of this kind are dense.
For two of them, `φ₀` and `φ₁`, the vector of the ring has the real coefficient
`n ^ (-1/2) * exp (π i x / n) * (φ₀ (x / n) + (-1) ^ x * φ₁ (x / n))` at the site `x`, `n = 4 r`. So
only sites in `I` occur. The values of this vector at the modes are Riemann sums and alternating
sums, and so is the square of its norm, because the sites are orthonormal for the real part of the
inner product. This gives convergence in norm.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace CftAnyons

/-! ### The embedding of the modes -/

/-- The embedding of the ring maps the unit vector of a mode to the basis vector of the mode.
Auxiliary to `module: sampled-fields.dense`. -/
theorem majoranaRingEmbedding_single {r : ℕ} (p : Fin 2 × Fin r) :
    majoranaRingEmbedding r (EuclideanSpace.single p 1) = twoBranchBasisVector (p.1, p.2) := by
  rw [← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis]
  exact Module.Basis.constr_basis _ _ _ _

/-- The span of the basis vectors of the two branches is dense.
Auxiliary to `module: sampled-fields.dense`. -/
theorem dense_span_twoBranchBasisVector :
    Dense (Submodule.span ℂ (Set.range twoBranchBasisVector) : Set TwoBranchL2) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  have h (p : Fin 2 × ℕ) : ⟪twoBranchBasisVector p, w⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).1 hw _ (Submodule.subset_span ⟨p, rfl⟩)
  refine WithLp.ofLp_injective 2
    (Prod.ext (lp.ext (funext fun m ↦ ?_)) (lp.ext (funext fun m ↦ ?_)))
  · simpa [twoBranchBasisVector, WithLp.prod_inner_apply, lp.inner_single_left] using h (0, m)
  · simpa [twoBranchBasisVector, WithLp.prod_inner_apply, lp.inner_single_left] using h (1, m)

/-- The value of a vector of the ring at a mode is its coefficient at the basis vector. -/
private theorem inner_majoranaRingEmbedding {r : ℕ} (v : MajoranaRingModes r) (β : Fin 2)
    {m : ℕ} (hm : m < r) :
    ⟪majoranaRingEmbedding r v, twoBranchBasisVector (β, m)⟫_ℂ = conj (v (β, ⟨m, hm⟩)) := by
  rw [show twoBranchBasisVector (β, m) = _ from
    (majoranaRingEmbedding_single (β, (⟨m, hm⟩ : Fin r))).symm, LinearIsometry.inner_map_map,
    EuclideanSpace.inner_single_right, one_mul]

/-! ### Continuous functions are dense -/

/-- A continuous function on the circle that describes a one-particle vector localised in `S`. -/
private structure IsSample (S : Set (OnePoint ℝ)) (φ : C(AddCircle (1 : ℝ), ℂ)) : Prop where
  conj_eq : ∀ t, conj (φ t) = fourier (1 : ℤ) t * φ t
  eq_zero : ∀ t, circleTurnPoint_periodic.lift t ∉ S → φ t = 0

/-- The one-particle vector of a continuous function has the norm of the function. -/
private theorem norm_sq_eq_integral {φ : C(AddCircle (1 : ℝ), ℂ)} {z : lp (fun _ : ℕ ↦ ℂ) 2}
    (hz : IsMajoranaVector (ContinuousMap.toLp 2 volume ℂ φ) z) :
    ‖z‖ ^ 2 = ∫ t, ‖φ t‖ ^ 2 := by
  obtain ⟨ι, hι, -⟩ := exists_isMajoranaVector_iff
  rw [← ι.norm_map, (hι _ _).1 hz, ← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousMap.inner_toLp,
    ← integral_re]
  · refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change (φ t * conj (φ t)).re = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  · exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The vectors of the continuous functions that vanish off an arc are dense in the space of the
arc. -/
private theorem exists_isSample_norm_sub_lt (I : ProperArc) {x : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : x ∈ majoranaSpace (I : Set (OnePoint ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ z, IsSample I φ ∧ IsMajoranaVector (ContinuousMap.toLp 2 volume ℂ φ) z ∧ ‖x - z‖ < ε := by
  obtain ⟨ι, hι, hrange⟩ := exists_isMajoranaVector_iff
  obtain ⟨g, hg, hgx⟩ := Lp.exists_continuousMap_norm_sub_lt (by simp)
    (I.isOpen.preimage continuous_circleTurnPoint_lift) ((mem_majoranaSpace_iff_ae hι).1 hx) hε
  have he (t : AddCircle (1 : ℝ)) : fourier (1 : ℤ) t * conj (fourier (1 : ℤ) t) = 1 := by
    rw [← fourier_neg, ← fourier_add, add_neg_cancel, fourier_zero]
  -- Symmetrise `g`.
  let φ : C(AddCircle (1 : ℝ), ℂ) := ⟨fun t ↦ 2⁻¹ * (g t + conj (fourier (1 : ℤ) t * g t)), by
    fun_prop⟩
  have hφ : IsSample I φ := by
    refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [φ, ContinuousMap.coe_mk, map_mul, map_add, Complex.conj_conj, map_inv₀,
        Complex.conj_ofNat]
      linear_combination -(2⁻¹ * conj (g t)) * he t
    · simp [φ, hg t ht]
  have hcoe : (ContinuousMap.toLp 2 volume ℂ φ : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume] φ :=
    ContinuousMap.coeFn_toLp volume φ
  obtain ⟨z, hz⟩ := hrange (ContinuousMap.toLp 2 volume ℂ φ) <| by
    filter_upwards [hcoe] with t ht
    rw [ht, hφ.conj_eq]
  refine ⟨φ, z, hφ, (hι _ _).2 hz, ?_⟩
  rw [← ι.norm_map, map_sub, hz]
  refine (Lp.norm_le_norm_of_ae_le ?_).trans_lt hgx
  filter_upwards [hcoe, ContinuousMap.coeFn_toLp (p := 2) volume (𝕜 := ℂ) g,
    ((hι _ x).2 rfl).1, Lp.coeFn_sub (ι x) (ContinuousMap.toLp 2 volume ℂ φ),
    Lp.coeFn_sub (ι x) (ContinuousMap.toLp 2 volume ℂ g)] with t h₁ h₂ h₃ h₄ h₅
  rw [h₄, h₅, Pi.sub_apply, Pi.sub_apply, h₁, h₂]
  have h₆ : ι x t = conj (fourier (1 : ℤ) t * ι x t) := by rw [← h₃, Complex.conj_conj]
  have h₇ : ι x t - φ t =
      2⁻¹ * (ι x t - g t) + 2⁻¹ * conj (fourier (1 : ℤ) t * (ι x t - g t)) := by
    simp only [φ, ContinuousMap.coe_mk, mul_sub, map_sub, ← h₆]
    ring
  rw [h₇]
  refine (norm_add_le _ _).trans_eq ?_
  have h₈ : ‖(fourier (1 : ℤ) t : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul, h₈, norm_inv, Complex.norm_ofNat]
  ring

/-! ### The lattice vector of two continuous functions -/

section lattice

variable {S : Set (OnePoint ℝ)} {φ₀ φ₁ : C(AddCircle (1 : ℝ), ℂ)}

variable (φ₀ φ₁) in
/-- The coefficient of the site `x`, up to the factor `n ^ (-1/2)`. It is real. -/
private noncomputable def sampleCoeff (r x : ℕ) : ℝ :=
  (Complex.exp (Real.pi * (x / (4 * r) : ℝ) * Complex.I) *
    (φ₀ ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) +
      (-1) ^ x * φ₁ ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)))).re

variable (φ₀ φ₁) in
/-- The vector of the ring for two continuous functions. -/
private noncomputable def sampleVector (r : ℕ) : MajoranaRingModes r :=
  (√(4 * r))⁻¹ • ∑ x ∈ range (4 * r), sampleCoeff φ₀ φ₁ r x • majoranaSite r x

private theorem IsSample.conj_exp_mul (h : IsSample S φ₀) (t : ℝ) :
    conj (Complex.exp (Real.pi * t * Complex.I) * φ₀ (t : AddCircle (1 : ℝ))) =
      Complex.exp (Real.pi * t * Complex.I) * φ₀ (t : AddCircle (1 : ℝ)) := by
  rw [map_mul, h.conj_eq, fourier_coe_apply, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp
  ring

private theorem ofReal_sampleCoeff (h₀ : IsSample S φ₀) (h₁ : IsSample S φ₁) (r x : ℕ) :
    (sampleCoeff φ₀ φ₁ r x : ℂ) = Complex.exp (Real.pi * (x / (4 * r) : ℝ) * Complex.I) *
      (φ₀ ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) +
        (-1) ^ x * φ₁ ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ))) := by
  rw [sampleCoeff, ← Complex.conj_eq_iff_re, mul_add, map_add, h₀.conj_exp_mul, mul_left_comm,
    map_mul, h₁.conj_exp_mul, map_pow, map_neg, map_one]

/-- Only the sites in `S` occur. -/
private theorem sampleVector_mem (h₀ : IsSample S φ₀) (h₁ : IsSample S φ₁) (r : ℕ) :
    sampleVector φ₀ φ₁ r ∈ Submodule.span ℝ (majoranaSitesIn r S) := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x hx ↦ ?_)
  by_cases hS : circleTurnPoint (x / (4 * r)) ∈ S
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, mem_range.1 hx, hS, rfl⟩)
  · have hS' : circleTurnPoint_periodic.lift ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) ∉ S := by
      rwa [Function.Periodic.lift_coe]
    rw [sampleCoeff, h₀.eq_zero _ hS', h₁.eq_zero _ hS']
    simp

/-- The means over the sites of a continuous function and an alternating one. -/
private theorem tendsto_sum_sites {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G G' : AddCircle (1 : ℝ) → E} (hG : Continuous G) (hG' : Continuous G') :
    Tendsto (fun r : ℕ ↦ (4 * r : ℝ)⁻¹ • ∑ x ∈ range (4 * r),
      (G ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) +
        (-1 : ℝ) ^ x • G' ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)))) atTop (𝓝 (∫ t, G t)) := by
  have h₁ := (UnitAddCircle.tendsto_smul_sum_range hG).comp
    (tendsto_id.const_mul_atTop' (r := 4) four_pos)
  have h₂ := (UnitAddCircle.tendsto_smul_sum_range_neg_one_pow hG').comp
    (tendsto_id.const_mul_atTop' (r := 2) two_pos)
  rw [← add_zero (∫ t, G t)]
  refine (h₁.add h₂).congr fun r ↦ ?_
  have h (r : ℕ) : 2 * (2 * r) = 4 * r := by ring
  simp only [Function.comp_apply, id_eq, h]
  simp only [Nat.cast_mul, Nat.cast_ofNat, sum_add_distrib, smul_add]

/-- The square of the norm of a real combination of the sites. -/
private theorem norm_sq_sum_majoranaSite (r : ℕ) (a : ℕ → ℝ) :
    ‖∑ x ∈ range (4 * r), a x • majoranaSite r x‖ ^ 2 = ∑ x ∈ range (4 * r), a x ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [inner_sum, map_sum, sum_eq_single_of_mem x hx]
  · rw [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul,
      re_inner_majoranaSite (mem_range.1 hx) (mem_range.1 hx), ite_eq_left rfl, mul_one, sq]
  · intro y hy hyx
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, RCLike.re_eq_complex_re,
      Complex.re_ofReal_mul, re_inner_majoranaSite (mem_range.1 hx) (mem_range.1 hy),
      ite_eq_right hyx.symm, mul_zero]

/-- The norms of the lattice vectors converge. -/
private theorem tendsto_norm_sq_sampleVector (h₀ : IsSample S φ₀) (h₁ : IsSample S φ₁) :
    Tendsto (fun r ↦ ‖sampleVector φ₀ φ₁ r‖ ^ 2) atTop
      (𝓝 (∫ t, (‖φ₀ t‖ ^ 2 + ‖φ₁ t‖ ^ 2))) := by
  refine (tendsto_sum_sites (G' := fun t ↦ 2 * (φ₀ t * conj (φ₁ t)).re) (by fun_prop)
    (by fun_prop)).congr fun r ↦ ?_
  rw [sampleVector, norm_smul, mul_pow, norm_sq_sum_majoranaSite, norm_inv, inv_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity), smul_eq_mul]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  have h : sampleCoeff φ₀ φ₁ r x ^ 2 = ‖(sampleCoeff φ₀ φ₁ r x : ℂ)‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs : ((-1 : ℝ) ^ x) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hs' : (-1 : ℂ) ^ x = ((-1 : ℝ) ^ x : ℝ) := by push_cast; rfl
  rw [h, ofReal_sampleCoeff h₀ h₁, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, hs']
  generalize (-1 : ℝ) ^ x = s at hs
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_ofReal, ← sq, hs, map_mul, Complex.conj_ofReal, mul_left_comm,
    Complex.re_ofReal_mul, smul_eq_mul]
  ring

private theorem inv_sqrt_mul_sqrt (r : ℕ) :
    (√(4 * r))⁻¹ * √(2 / (4 * r)) = √2 * (4 * r : ℝ)⁻¹ := by
  rw [Real.sqrt_div zero_le_two, div_eq_mul_inv, mul_left_comm, ← mul_inv,
    Real.mul_self_sqrt (by positivity)]

/-- The values of the lattice vector at the modes near the momentum `0`. -/
private theorem sampleVector_apply_zero (h₀ : IsSample S φ₀) (h₁ : IsSample S φ₁) {r m : ℕ}
    (hm : m < r) :
    sampleVector φ₀ φ₁ r (0, ⟨m, hm⟩) = √2 * ((4 * r : ℝ)⁻¹ • ∑ x ∈ range (4 * r),
      (fourier (-m : ℤ) ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) *
          φ₀ ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) +
        (-1 : ℝ) ^ x • (fourier (-m : ℤ) ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) *
          φ₁ ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ))))) := by
  simp only [sampleVector, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, majoranaSite,
    ← Complex.coe_smul, smul_eq_mul, mul_sum, ofReal_sampleCoeff h₀ h₁, ite_true]
  refine sum_congr rfl fun x _ ↦ ?_
  have key : (fourier (-m : ℤ) ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) : ℂ) =
      Complex.exp (Real.pi * (x / (4 * r) : ℝ) * Complex.I) *
        Complex.exp (-(2 * Real.pi * (m + 1 / 2) * x / (4 * r)) * Complex.I) := by
    rw [fourier_coe_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h := congrArg ((↑) : ℝ → ℂ) (inv_sqrt_mul_sqrt r)
  rw [Complex.ofReal_mul, Complex.ofReal_mul] at h
  rw [key, ← mul_assoc (√2 : ℂ), ← h]
  push_cast
  ring

/-- The values of the lattice vector at the modes near the momentum `π`. -/
private theorem sampleVector_apply_one (h₀ : IsSample S φ₀) (h₁ : IsSample S φ₁) {r m : ℕ}
    (hm : m < r) :
    sampleVector φ₀ φ₁ r (1, ⟨m, hm⟩) = √2 * ((4 * r : ℝ)⁻¹ • ∑ x ∈ range (4 * r),
      (fourier (-(-m - 1) : ℤ) ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) *
          φ₁ ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) +
        (-1 : ℝ) ^ x • (fourier (-(-m - 1) : ℤ) ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) *
          φ₀ ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ))))) := by
  simp only [sampleVector, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, majoranaSite,
    ← Complex.coe_smul, smul_eq_mul, mul_sum, ofReal_sampleCoeff h₀ h₁, one_ne_zero, ite_false]
  refine sum_congr rfl fun x _ ↦ ?_
  have key : (fourier (-(-m - 1) : ℤ) ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) : ℂ) =
      Complex.exp (Real.pi * (x / (4 * r) : ℝ) * Complex.I) *
        Complex.exp (2 * Real.pi * (m + 1 / 2) * x / (4 * r) * Complex.I) := by
    rw [fourier_coe_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h := congrArg ((↑) : ℝ → ℂ) (inv_sqrt_mul_sqrt r)
  rw [Complex.ofReal_mul, Complex.ofReal_mul] at h
  have hs : (-1 : ℂ) ^ x * (-1) ^ x = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [key, ← mul_assoc (√2 : ℂ), ← h]
  push_cast
  linear_combination (√(4 * r) : ℂ)⁻¹ * √(2 / (4 * r)) *
    Complex.exp (Real.pi * (x / (4 * r)) * Complex.I) *
    Complex.exp (2 * Real.pi * (m + 1 / 2) * x / (4 * r) * Complex.I) *
    φ₁ ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) * hs

private theorem fourierCoeff_toLp_eq (φ : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    fourierCoeff (ContinuousMap.toLp 2 volume ℂ φ) n = ∫ t, fourier (-n) t * φ t := by
  rw [fourierCoeff, ← AddCircle.volume_eq_haarAddCircle_one]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) volume (𝕜 := ℂ) φ] with t ht
  rw [ht, smul_eq_mul]

/-- The lattice vectors of two continuous functions converge to the vector of the two functions. -/
private theorem tendsto_sampleVector (h₀ : IsSample S φ₀) (h₁ : IsSample S φ₁)
    {z₀ z₁ : lp (fun _ : ℕ ↦ ℂ) 2} (hz₀ : IsMajoranaVector (ContinuousMap.toLp 2 volume ℂ φ₀) z₀)
    (hz₁ : IsMajoranaVector (ContinuousMap.toLp 2 volume ℂ φ₁) z₁) :
    Tendsto (fun r ↦ majoranaRingEmbedding r (sampleVector φ₀ φ₁ r)) atTop
      (𝓝 (WithLp.toLp 2 (star z₀, z₁) : TwoBranchL2)) := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  refine tendsto_of_tendsto_norm_of_dense_span dense_span_twoBranchBasisVector ?_ ?_
  · have h : ‖(WithLp.toLp 2 (star z₀, z₁) : TwoBranchL2)‖ ^ 2 =
        ∫ t, (‖φ₀ t‖ ^ 2 + ‖φ₁ t‖ ^ 2) := by
      rw [WithLp.prod_norm_sq_eq_of_L2, integral_add, ← norm_sq_eq_integral hz₀,
        ← norm_sq_eq_integral hz₁]
      · exact congrArg (· ^ 2 + _) (norm_star z₀)
      all_goals
        exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa [← h] using (tendsto_norm_sq_sampleVector h₀ h₁).sqrt
  · rintro _ ⟨⟨β, m⟩, rfl⟩
    fin_cases β
    · have hu : ⟪(WithLp.toLp 2 (star z₀, z₁) : TwoBranchL2), twoBranchBasisVector (0, m)⟫_ℂ =
          conj (√2 * ∫ t, fourier (-m : ℤ) t * φ₀ t) := by
        rw [← fourierCoeff_toLp_eq, map_mul, Complex.conj_ofReal, ← hz₀.2 m]
        simp [twoBranchBasisVector, WithLp.prod_inner_apply, lp.inner_single_right]
      have hlim := ((Complex.continuous_conj.tendsto _).comp ((tendsto_sum_sites
        (G := fun t ↦ fourier (-m : ℤ) t * φ₀ t) (G' := fun t ↦ fourier (-m : ℤ) t * φ₁ t)
        (by fun_prop) (by fun_prop)).const_mul (√2 : ℂ)))
      refine (hu ▸ hlim).congr' ?_
      filter_upwards [eventually_gt_atTop m] with r hr
      exact ((inner_majoranaRingEmbedding _ 0 hr).trans
        (congrArg _ (sampleVector_apply_zero h₀ h₁ hr))).symm
    · have hu : ⟪(WithLp.toLp 2 (star z₀, z₁) : TwoBranchL2), twoBranchBasisVector (1, m)⟫_ℂ =
          conj (√2 * ∫ t, fourier (-(-m - 1) : ℤ) t * φ₁ t) := by
        rw [← fourierCoeff_toLp_eq, hz₁.fourierCoeff_neg_sub_one, mul_div_cancel₀ _ h2]
        simp [twoBranchBasisVector, WithLp.prod_inner_apply, lp.inner_single_right]
      have hlim := ((Complex.continuous_conj.tendsto _).comp ((tendsto_sum_sites
        (G := fun t ↦ fourier (-(-m - 1) : ℤ) t * φ₁ t)
        (G' := fun t ↦ fourier (-(-m - 1) : ℤ) t * φ₀ t)
        (by fun_prop) (by fun_prop)).const_mul (√2 : ℂ)))
      refine (hu ▸ hlim).congr' ?_
      filter_upwards [eventually_gt_atTop m] with r hr
      exact ((inner_majoranaRingEmbedding _ 1 hr).trans
        (congrArg _ (sampleVector_apply_one h₀ h₁ hr))).symm

end lattice

/-- Every one-particle vector of two branches that is localised in the proper arc `I` is a limit of
vectors of the rings with `4 r` sites that are real combinations of the sites in `I`.
`module: sampled-fields.dense` -/
theorem exists_tendsto_majoranaSite_span (I : ProperArc) {f : TwoBranchL2}
    (hf : f ∈ twoBranchSpace (I : Set (OnePoint ℝ))) :
    ∃ g : ∀ r, MajoranaRingModes r, (∀ r, g r ∈ Submodule.span ℝ (majoranaSitesIn r I)) ∧
      Tendsto (fun r ↦ majoranaRingEmbedding r (g r)) atTop (𝓝 f) := by
  let L (r : ℕ) : Set TwoBranchL2 :=
    majoranaRingEmbedding r '' (Submodule.span ℝ (majoranaSitesIn r I) : Set (MajoranaRingModes r))
  have hL (r : ℕ) : (L r).Nonempty := ⟨_, 0, zero_mem _, rfl⟩
  -- The limits form a closed set, so it is enough to approximate `f`.
  suffices h : f ∈ {x | ∃ g : ℕ → TwoBranchL2, (∀ r, g r ∈ L r) ∧ Tendsto g atTop (𝓝 x)} by
    obtain ⟨g, hg, hgf⟩ := h
    choose v hv hvg using hg
    exact ⟨v, hv, by simpa only [hvg] using hgf⟩
  rw [← (isClosed_setOf_exists_seq_mem_tendsto hL).closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨φ₀, z₀, hφ₀, hz₀, h₀⟩ := exists_isSample_norm_sub_lt I hf.1 (half_pos hε)
  obtain ⟨φ₁, z₁, hφ₁, hz₁, h₁⟩ := exists_isSample_norm_sub_lt I hf.2 (half_pos hε)
  refine ⟨WithLp.toLp 2 (star z₀, z₁), ⟨_, fun r ↦ ⟨_, sampleVector_mem hφ₀ hφ₁ r, rfl⟩,
    tendsto_sampleVector hφ₀ hφ₁ hz₀ hz₁⟩, ?_⟩
  have hsub : f - WithLp.toLp 2 (star z₀, z₁) =
      WithLp.toLp 2 (star (star f.fst - z₀), 0) + WithLp.toLp 2 (0, f.snd - z₁) :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  rw [dist_eq_norm, hsub]
  refine (norm_add_le _ _).trans_lt ?_
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, norm_star]
  linarith

end CftAnyons
