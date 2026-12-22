/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.UnitSite
public import CftAnyons.ForMathlib.HeatTraceEigenbasis
public import CftAnyons.ForMathlib.OperatorExponential
public import CftAnyons.Results.Carrier.RingClockForm
public import CftAnyons.Results.Carrier.RingClockLocal
public import CftAnyons.Results.Carrier.RingClockTransport
public import CftAnyons.Results.Carrier.RingDimensionBound
public import CftAnyons.Results.Carrier.TraceNorm

/-!
# The unused part of the neutral ring in the heat

The clock Hamiltonian of the neutral ring preserves the words of unit copies and has energy at least
`N ^ 108 / 2` off them. So its heat is the heat on words up to an error that is the dimension of the
ring times `exp (-t N ^ 108 / 2)`. The dimension grows at most like `exp (a N ^ 2)` when a block has
`O(log N)` cells, so the error tends to zero.

## Main results

* `CategoryTheory.Center.traceNorm_exp_clockHamiltonian_sub_le`: the heat splits.
* `CategoryTheory.Center.tendsto_finrank_mul_exp_unused`: the error tends to zero.
-/

@[expose] public section

universe v u

open scoped CategoryTheory.DaggerCategory InnerProductSpace
open CftAnyons CftAnyons.UnitChart ContinuousLinearMap Filter Topology

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing

section Operators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The heat off a reducing subspace with energy at least `μ` there. -/
private theorem traceNorm_exp_comp_le (H Q : F →L[ℂ] F) (hH : IsSelfAdjoint H)
    (hQ : IsStarProjection Q) (hc : Commute H Q) {μ : ℝ}
    (hμ : ∀ x, μ * ‖Q x‖ ^ 2 ≤ (⟪Q x, H (Q x)⟫_ℂ).re) {t : ℝ} (ht : 0 ≤ t) :
    traceNorm (NormedSpace.exp (-t • H) ∘L Q) ≤ Module.finrank ℂ F * Real.exp (-t * μ) := by
  have hself (x : F) : ⟪x, Q x⟫_ℂ = ((‖Q x‖ ^ 2 : ℝ) : ℂ) := by
    have h₁ : Q (Q x) = Q x := DFunLike.congr_fun hQ.isIdempotentElem.eq x
    have h₂ := hQ.isSelfAdjoint.isSymmetric x (Q x)
    simp only [coe_coe, h₁] at h₂
    rw [← h₂, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hcexp : Commute (NormedSpace.exp (-t • H)) Q := (hc.smul_left (-t)).exp_left
  have hpos : 0 ≤ NormedSpace.exp (-t • H) ∘L Q := by
    have h₁ : 0 ≤ NormedSpace.exp (-t • H) := ((IsSelfAdjoint.all (-t)).smul hH).exp_nonneg
    have h₂ := star_left_conjugate_nonneg h₁ Q
    rwa [hQ.isSelfAdjoint.star_eq, mul_assoc, hcexp.eq, ← mul_assoc, hQ.isIdempotentElem.eq,
      ← hcexp.eq] at h₂
  have hsym := hH.isSymmetric
  let e := hsym.eigenvectorBasis rfl
  have he (i) : H (e i) = (hsym.eigenvalues rfl i : ℂ) • e i := hsym.apply_eigenvectorBasis rfl i
  have htr : traceNorm (NormedSpace.exp (-t • H) ∘L Q) =
      ∑ i, Real.exp (-t * hsym.eigenvalues rfl i) * (⟪e i, Q (e i)⟫_ℂ).re := by
    rw [← re_trace_exp_neg_smul_comp_eq_sum H Q t e _ he, ← traceNorm_of_nonneg _ hpos,
      Complex.ofReal_re]
  rw [htr]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (b := ∑ _i : Fin (Module.finrank ℂ F), Real.exp (-t * μ)) (by simp)
  rw [hself, Complex.ofReal_re]
  have hle : ‖Q (e i)‖ ^ 2 ≤ 1 := by
    have := (Q.le_opNorm (e i)).trans (mul_le_mul_of_nonneg_right hQ.norm_le (norm_nonneg _))
    rw [e.norm_eq_one, one_mul] at this
    exact pow_le_one₀ (norm_nonneg _) this
  have hen := hμ (e i)
  rw [show H (Q (e i)) = (hsym.eigenvalues rfl i : ℂ) • Q (e i) by
      rw [← map_smul, ← he]; exact DFunLike.congr_fun hc.eq (e i),
    inner_smul_right, Complex.re_ofReal_mul,
    show (⟪Q (e i), Q (e i)⟫_ℂ).re = ‖Q (e i)‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at hen
  rcases (sq_nonneg ‖Q (e i)‖).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    positivity
  · have hge := le_of_mul_le_mul_right hen h0
    calc _ ≤ Real.exp (-t * μ) * 1 := by
          gcongr ?_ * ?_
          exact Real.exp_le_exp.2 (by nlinarith)
      _ = _ := mul_one _

/-- The heat of an operator that an isometry `J` intertwines with `A`, with energy at least `μ` off
the range of `J`. -/
private theorem traceNorm_exp_sub_le (J : E →L[ℂ] F) (hJ : adjoint J ∘L J = 1) (H : F →L[ℂ] F)
    (hH : IsSelfAdjoint H) (A T : E →L[ℂ] E) (hHJ : H ∘L J = J ∘L A) {μ : ℝ}
    (hμ : ∀ x ∈ (LinearMap.range (J : E →ₗ[ℂ] F))ᗮ, μ * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re)
    {t : ℝ} (ht : 0 ≤ t) :
    traceNorm (NormedSpace.exp (-t • H) - J ∘L T ∘L adjoint J) ≤
      traceNorm (NormedSpace.exp (-t • A) - T) + Module.finrank ℂ F * Real.exp (-t * μ) := by
  have hJJ (x : E) : adjoint J (J x) = x := DFunLike.congr_fun hJ x
  have hP : IsStarProjection (J ∘L adjoint J) := by
    refine ⟨?_, ?_⟩
    · ext x
      simp [hJJ]
    · rw [isSelfAdjoint_iff, star_eq_adjoint, adjoint_comp, adjoint_adjoint]
  have hc : Commute H (J ∘L adjoint J) := by
    have h₁ : (J ∘L adjoint J) * (H * (J ∘L adjoint J)) = H * (J ∘L adjoint J) := by
      ext x
      have e : H (J (adjoint J x)) = J (A (adjoint J x)) := DFunLike.congr_fun hHJ _
      simp [e, hJJ]
    have h₂ := congrArg star h₁
    simp only [star_mul, hP.isSelfAdjoint.star_eq, hH.star_eq] at h₂
    exact h₁.symm.trans (by rw [← mul_assoc, h₂])
  have hexp : NormedSpace.exp (-t • H) ∘L J = J ∘L NormedSpace.exp (-t • A) :=
    exp_comp_eq_comp_exp (by rw [smul_comp, comp_smul, hHJ])
  have hQμ (x : F) : μ * ‖(1 - J ∘L adjoint J) x‖ ^ 2 ≤
      (⟪(1 - J ∘L adjoint J) x, H ((1 - J ∘L adjoint J) x)⟫_ℂ).re := by
    refine hμ _ ((Submodule.mem_orthogonal _ _).2 ?_)
    rintro _ ⟨y, rfl⟩
    rw [coe_coe, ← adjoint_inner_right]
    simp [hJJ]
  have hnorm : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul, (norm_map_iff_adjoint_comp_self J).2 hJ]
  have hnorm' : ‖adjoint J‖ ≤ 1 := (LinearIsometryEquiv.norm_map adjoint J).trans_le hnorm
  calc traceNorm (NormedSpace.exp (-t • H) - J ∘L T ∘L adjoint J)
      = traceNorm (J ∘L (NormedSpace.exp (-t • A) - T) ∘L adjoint J +
          NormedSpace.exp (-t • H) ∘L (1 - J ∘L adjoint J)) := by
        congr 1
        have e : NormedSpace.exp (-t • H) ∘L (J ∘L adjoint J) =
            J ∘L NormedSpace.exp (-t • A) ∘L adjoint J := congrArg (· ∘L adjoint J) hexp
        rw [comp_sub, e, sub_comp, comp_sub, one_def, comp_id]
        abel
    _ ≤ _ := (traceNorm_add_le _ _).trans <| add_le_add
        ((traceNorm_comp_comp_le _ _ _).trans ?_)
        (traceNorm_exp_comp_le H _ hH hP.one_sub ((Commute.one_right H).sub_right hc) hQμ ht)
  have h := traceNorm_nonneg (NormedSpace.exp (-t • A) - T)
  calc _ ≤ 1 * traceNorm (NormedSpace.exp (-t • A) - T) * 1 := by gcongr
    _ = _ := by ring

end Operators

/-- The heat of the clock Hamiltonian on the neutral ring is the heat on words up to the dimension
of the ring times `exp (-t N ^ 108 / 2)`. `module: neutral-ring-unused.heat` -/
theorem traceNorm_exp_clockHamiltonian_sub_le {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (B B' : C) [ExactPairing B B'] [IsStandard B B']
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [IsStandard (𝟙_ (Center C)).1 (𝟙_ C)]
    {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {b : Letter n R V → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (hK : IsSelfAdjoint K)
    (hKN : ‖K‖ ≤ (n * R : ℕ)) (T : Words n R V →L[ℂ] Words n R V) {t : ℝ} (ht : 0 ≤ t) :
    let N : ℝ := (n * R : ℕ)
    let J := wordToRing B b
    traceNorm (NormedSpace.exp (-t • clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' b h K) -
        J ∘L T ∘L adjoint J) ≤
      traceNorm (NormedSpace.exp (-t • wordHamiltonian K) - T) +
        Module.finrank ℂ (RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) *
          Real.exp (-t * ((N ^ 2) ^ 54 / 2)) := by
  intro N J
  have hz : (𝟙_ (Center C)).2.IsUnitary := (isUnitary C).prop_unit
  obtain ⟨hJ, hran, hHJ⟩ := clockHamiltonian_comp_wordToRing B B' hb h K
  have hH : IsSelfAdjoint (clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' b h K) := by
    rw [clockHamiltonian_eq]
    exact ((IsSelfAdjoint.all _).smul (ringClockSelector_spec _ hz _ B B' hb h).1).add
      (ringClockRemainder_spec _ hz _ B B' hb h hK).1
  refine traceNorm_exp_sub_le J hJ _ hH _ T hHJ (fun x hx ↦ ?_) ht
  exact clockHamiltonian_ge_of_unused _ hz _ B B' hb h hK hKN x (hran ▸ hx)

/-- For blocks of at most `L (1 + log N)` cells the dimension of the neutral ring of `N` blocks
times `exp (-t N ^ 108 / 2)` tends to zero. `module: neutral-ring-unused.tail` -/
theorem tendsto_finrank_mul_exp_unused {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (Y : C) {N m : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (L : ℝ) (hm : ∀ k, (m k : ℝ) ≤ L * (1 + Real.log (N k)))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k ↦ (Module.finrank ℂ (𝟙_ C ⟶ tensorPow (tensorPow Y (m k)) (N k)) : ℝ) *
      Real.exp (-t * ((((N k : ℝ) ^ 2) ^ 54) / 2))) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := exists_finrank_hom_tensorPow_le (𝟙_ C) Y
  let c' : ℝ := max c 1
  have hc1 : 1 ≤ c' := le_max_right _ _
  have hdim (m N : ℕ) : (Module.finrank ℂ (𝟙_ C ⟶ tensorPow (tensorPow Y m) N) : ℝ) ≤
      c' ^ (N * m + 1) := by
    rw [(Linear.homCongr ℂ (Iso.refl (𝟙_ C)) (blockPowerIso Y m N)).finrank_eq]
    calc _ ≤ (c : ℝ) ^ (N * m + 1) := by exact_mod_cast hc (N * m)
      _ ≤ _ := by gcongr; exact le_max_left _ _
  let a : ℝ := (max L 0 + 1) * Real.log c'
  have hNr : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hNr)
  filter_upwards [hNr.eventually_ge_atTop 1, hNr.eventually_ge_atTop (2 * (a + 1) / t)]
    with k h1 h2
  set x : ℝ := (N k : ℝ)
  have hx : x ^ 3 ≤ (x ^ 2) ^ 54 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by norm_num)
  have hlog : 0 ≤ Real.log c' := Real.log_nonneg hc1
  have hm' : (m k : ℝ) ≤ max L 0 * x := (hm k).trans <| by
    have := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
    have h0 := Real.log_nonneg h1
    calc L * (1 + Real.log x) ≤ max L 0 * (1 + Real.log x) := by gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr; linarith
  have hexpo : ((N k * m k + 1 : ℕ) : ℝ) ≤ (max L 0 + 1) * x ^ 2 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hm' (zero_le_one.trans h1)]
  have hd : (Module.finrank ℂ (𝟙_ C ⟶ tensorPow (tensorPow Y (m k)) (N k)) : ℝ) ≤
      Real.exp (a * x ^ 2) := by
    refine (hdim _ _).trans ?_
    rw [← Real.exp_log (zero_lt_one.trans_le hc1), ← Real.exp_nat_mul, Real.exp_le_exp]
    calc _ ≤ (max L 0 + 1) * x ^ 2 * Real.log c' := by gcongr
      _ = _ := by ring
  have hta : a + 1 ≤ t * x / 2 := by
    rw [div_le_iff₀ ht] at h2
    linarith
  calc _ ≤ Real.exp (a * x ^ 2) * Real.exp (-t * ((x ^ 2) ^ 54 / 2)) := by gcongr
    _ = Real.exp (a * x ^ 2 + -t * ((x ^ 2) ^ 54 / 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-x) := Real.exp_le_exp.2 <| by
        have e₁ : t * x ^ 3 ≤ t * (x ^ 2) ^ 54 := by gcongr
        have e₂ : (a + 1) * x ^ 2 ≤ t * x / 2 * x ^ 2 := by gcongr
        nlinarith

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

-- With `k` cells in a block and `2 ^ k` blocks the unused part of the heat disappears.
example (Y : C) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k ↦ (Module.finrank ℂ (𝟙_ C ⟶ tensorPow (tensorPow Y k) (2 ^ k)) : ℝ) *
      Real.exp (-t * (((((2 ^ k : ℕ) : ℝ) ^ 2) ^ 54) / 2))) atTop (𝓝 0) := by
  refine tendsto_finrank_mul_exp_unused Y (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) 2
    (fun k ↦ ?_) ht
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h : (1 : ℝ) - 2⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos two_pos
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

-- For `K = 0` the clock heat on the ring is that on words up to the unused part.
example (B B' : C) [ExactPairing B B'] [IsStandard B B']
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [IsStandard (𝟙_ (Center C)).1 (𝟙_ C)]
    {n R : ℕ} {b : Letter n R (Fin 2) → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R) :
    traceNorm (NormedSpace.exp (-(1 : ℝ) •
        clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' b h 0) -
      wordToRing B b ∘L NormedSpace.exp (-(1 : ℝ) • wordHamiltonian 0) ∘L
        adjoint (wordToRing B b)) ≤
      Module.finrank ℂ (RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) *
        Real.exp (-1 * ((((n * R : ℕ) : ℝ) ^ 2) ^ 54 / 2)) := by
  have := traceNorm_exp_clockHamiltonian_sub_le B B' hb h 0 (.zero _)
    (by rw [norm_zero]; positivity) (NormedSpace.exp (-(1 : ℝ) • wordHamiltonian 0)) zero_le_one
  rw [sub_self, traceNorm_zero] at this
  exact this.trans_eq (zero_add _)

end CategoryTheory.Center
