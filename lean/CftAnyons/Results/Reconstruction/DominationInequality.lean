/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DominationDefect
public import CftAnyons.ForMathlib.FiniteOperatorAlgebra
public import CftAnyons.ForMathlib.OperatorAmplification
public import CftAnyons.ForMathlib.OperatorTrace

/-! # The finite-dimensional domination inequalities -/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap

namespace CftAnyons

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℂ K] in
private theorem trace_mul_eq_sum_weighted_inner (b : OrthonormalBasis ι ℂ K) (g : ι → ℝ)
    (hg : ∀ j, 0 ≤ g j) (G : K →L[ℂ] K) (hG : ∀ j, G (b j) = (g j : ℂ) • b j)
    (F : K →L[ℂ] K) :
    LinearMap.trace ℂ K (G ∘L F) = ∑ j, ⟪(√(g j) : ℂ) • b j, F ((√(g j) : ℂ) • b j)⟫_ℂ := by
  change LinearMap.trace ℂ K (G.toLinearMap * F.toLinearMap) = _
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro j _
  change ⟪b j, F (G (b j))⟫_ℂ = _
  simp only [hG, map_smul, inner_smul_right,
    inner_smul_left, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hg j)]

private theorem norm_sq_sqrt_apply (F : K →L[ℂ] K) (hF : 0 ≤ F) (x : K) :
    ‖CFC.sqrt F x‖ ^ 2 = (⟪x, F x⟫_ℂ).re := by
  rw [apply_norm_sq_eq_inner_adjoint_right, ← star_eq_adjoint]
  change (⟪x, (star (CFC.sqrt F) * CFC.sqrt F) x⟫_ℂ).re = _
  rw [(CFC.sqrt_nonneg F).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self F hF]

private theorem exists_defect_bound (D : StarSubalgebra ℂ (K →L[ℂ] K)) (Ω : K)
    (b : OrthonormalBasis ι ℂ K) (g : ι → ℝ) (hg : ∀ j, 0 ≤ g j)
    (G : K →L[ℂ] K) (hG : ∀ j, G (b j) = (g j : ℂ) • b j) (L : ℝ) :
    ∃ S : K →L[ℂ] K, (∑ j, ‖S (b j)‖ ^ 2) ≤ dominationDefect D Ω G L ∧
      ∀ F : D, ∑ j, ‖F.val ((√(g j) : ℂ) • b j)‖ ^ 2 ≤
        L * ‖F.val Ω‖ ^ 2 + ∑ j, ‖F.val (S (b j))‖ ^ 2 := by
  classical
  let ℓ : D →ₗ[ℂ] ℂ :=
    (traceₗ.comp (LinearMap.mul ℂ _ G) -
      (L : ℂ) • (innerSL ℂ Ω).toLinearMap.comp (apply ℂ _ Ω).toLinearMap).comp
      D.subtype.toLinearMap
  have hℓ (F : D) : ℓ F = traceₗ (G * (F : K →L[ℂ] K)) -
      (L : ℂ) * ⟪Ω, F.val Ω⟫_ℂ := rfl
  have herm (x : K) (F : K →L[ℂ] K) :
      ⟪x, star F x⟫_ℂ = star ⟪x, F x⟫_ℂ := by
    rw [star_eq_adjoint, adjoint_inner_right]
    exact (inner_conj_symm (F x) x).symm
  obtain ⟨Y, hY, hYeq⟩ := D.exists_isSelfAdjoint_traceₗ_mul_eq ℓ (by
    intro F
    rw [hℓ, hℓ]
    change (LinearMap.trace ℂ K (G ∘L star (F : K →L[ℂ] K))) -
      (L : ℂ) * ⟪Ω, star (F : K →L[ℂ] K) Ω⟫_ℂ =
      star (LinearMap.trace ℂ K (G ∘L (F : K →L[ℂ] K)) - (L : ℂ) * ⟪Ω, F.val Ω⟫_ℂ)
    simp only [trace_mul_eq_sum_weighted_inner b g hg G hG, herm, star_sub, star_mul,
      star_sum, Complex.star_def, Complex.conj_ofReal, mul_comm])
  let y : K →L[ℂ] K := Y
  obtain ⟨P, hPD, hP₀, hP₁, hΔ₀, hΔy⟩ := D.exists_effect_mul_eq_positivePart Y.property hY
  let Δ := y * P
  let S := CFC.sqrt Δ
  have hS : star S = S := (CFC.sqrt_nonneg Δ).isSelfAdjoint.star_eq
  have hSS : S * S = Δ := CFC.sqrt_mul_sqrt_self Δ hΔ₀
  have htrace (A : K →L[ℂ] K) :
      (traceₗ (star A * A)).re = ∑ j, ‖A (b j)‖ ^ 2 := by
    rw [traceₗ_star_mul_eq_sum_inner b, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hDef : (traceₗ Δ).re ≤ dominationDefect D Ω G L := by
    have hh := le_dominationDefect_of_effect Ω G L hPD hP₀ hP₁
    rw [show traceₗ Δ = ℓ ⟨P, hPD⟩ from hYeq ⟨P, hPD⟩, hℓ]
    simpa only [traceₗ_apply, mul_def, Complex.sub_re, Complex.re_ofReal_mul] using hh
  refine ⟨S, ?_, ?_⟩
  · rw [← htrace, hS, hSS]
    exact hDef
  intro F
  let f : K →L[ℂ] K := F
  have hpos : (f ∘L (Δ - y) ∘L f.adjoint).IsPositive :=
    (le_def.mp hΔy).conj_adjoint f
  have hmono : (traceₗ (y * (star f * f))).re ≤ (traceₗ (Δ * (star f * f))).re := by
    have hh := Complex.nonneg_iff.mp hpos.toLinearMap.trace_nonneg |>.1
    change 0 ≤ (traceₗ (f * (Δ - y) * star f)).re at hh
    rwa [traceₗ_mul_comm, ← mul_assoc, traceₗ_mul_comm (star f * f), sub_mul,
      map_sub, Complex.sub_re, sub_nonneg] at hh
  have hfS : traceₗ (star (f * S) * (f * S)) = traceₗ (Δ * (star f * f)) := by
    rw [star_mul, hS]
    calc
      _ = traceₗ ((S * (star f * f) * S) : K →L[ℂ] K) := by
        congr 1
      _ = _ := by rw [traceₗ_mul_comm _ S, ← mul_assoc, hSS]
  have hFt : traceₗ (y * (star f * f)) = ℓ (star F * F) := hYeq (star F * F)
  rw [hℓ] at hFt
  have heval (x : K) : (⟪x, (star f * f) x⟫_ℂ).re = ‖f x‖ ^ 2 :=
    (f.apply_norm_sq_eq_inner_adjoint_right x).symm
  change _ ≤ (traceₗ (Δ * (star f * f))).re at hmono
  rw [hFt, ← hfS, htrace, Complex.sub_re, Complex.re_ofReal_mul] at hmono
  change (LinearMap.trace ℂ K (G ∘L (star f * f))).re -
      L * (⟪Ω, (star f * f) Ω⟫_ℂ).re ≤ _ at hmono
  rw [trace_mul_eq_sum_weighted_inner b g hg G hG, Complex.re_sum] at hmono
  simp only [heval] at hmono
  simpa only [mul_apply_eq_comp, add_comm] using sub_le_iff_le_add.mp hmono

/-- An admissible column achieves squared preparation error at most the domination defect.
`module: domination-inequality.column` -/
theorem exists_column_le_dominationDefect (D : StarSubalgebra ℂ (K →L[ℂ] K)) (Ω : K)
    (b : OrthonormalBasis ι ℂ K) (g : ι → ℝ) (hg : ∀ j, 0 ≤ g j)
    (G : K →L[ℂ] K) (hG : ∀ j, G (b j) = (g j : ℂ) • b j) (L : ℝ) (hL : 0 ≤ L) :
    ∃ A : ι → K →L[ℂ] K, (∀ j, A j ∈ Set.centralizer (D : Set (K →L[ℂ] K))) ∧
      ∑ j, star (A j) * A j ≤ (L : ℂ) • 1 ∧
      ∑ j, ‖(√(g j) : ℂ) • b j - A j Ω‖ ^ 2 ≤ dominationDefect D Ω G L := by
  classical
  obtain ⟨S, hS, hFS⟩ := exists_defect_bound D Ω b g hg G hG L
  let η (j : ι) : K := (√(g j) : ℂ) • b j
  let u : PiLp 2 (fun _ : Option ι ↦ K) :=
    WithLp.toLp 2 (fun j ↦ j.elim ((√L : ℂ) • Ω) (fun k ↦ S (b k)))
  let v : PiLp 2 (fun _ : ι ↦ K) := WithLp.toLp 2 η
  have hsqrt (x : K) : ‖(√L : ℂ) • x‖ ^ 2 = L * ‖x‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hL]
  obtain ⟨T, hT, hTu, hcomm⟩ := exists_intertwiner_of_orbit_norm_le D u v (by
    intro F
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
    simpa only [piLpDiagonal_apply, u, v, η, WithLp.ofLp_toLp, Option.elim_none,
      Option.elim_some, map_smul, hsqrt] using hFS F)
  let J : K →L[ℂ] PiLp 2 (fun _ : Option ι ↦ K) := LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
      (LinearMap.single ℂ (fun _ : Option ι ↦ K) none))
  have hJ (x : K) : J x = PiLp.single 2 none x := rfl
  let A (j : ι) : K →L[ℂ] K := (PiLp.proj 2 (fun _ : ι ↦ K) j).comp
    (T.comp (J.comp ((√L : ℂ) • (1 : K →L[ℂ] K))))
  have hA (j : ι) (x : K) : A j x = T (J ((√L : ℂ) • x)) j := rfl
  refine ⟨A, ?_, (sum_star_mul_self_le_smul_one_iff A L).mpr ?_, ?_⟩
  · intro j F hF
    ext x
    change F (A j x) = A j (F x)
    simp only [hA, ← map_smul]
    have hj : J (F ((√L : ℂ) • x)) =
        piLpDiagonal (K := K) (Option ι) F (J ((√L : ℂ) • x)) := by
      ext k
      simp only [hJ, piLpDiagonal_apply, PiLp.single_apply]
      cases k <;> simp
    rw [hj, hcomm ⟨F, hF⟩]
    rfl
  · intro x
    have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hT (J ((√L : ℂ) • x)))
    rwa [hJ, PiLp.norm_single, hsqrt, PiLp.norm_sq_eq_of_L2] at hh
  · have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hT (u - J ((√L : ℂ) • Ω)))
    rw [map_sub, hTu, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hh
    have hu : ∑ k, ‖(u - J ((√L : ℂ) • Ω)) k‖ ^ 2 = ∑ j, ‖S (b j)‖ ^ 2 := by
      rw [Fintype.sum_option]
      simp [u, hJ]
    rw [hu] at hh
    exact hh.trans hS

/-- The defect is bounded by the preparation error of every admissible column.
`module: domination-inequality.defect_le` -/
theorem dominationDefect_le_of_column (D : StarSubalgebra ℂ (K →L[ℂ] K)) (Ω : K)
    (b : OrthonormalBasis ι ℂ K) (g : ι → ℝ) (hg : ∀ j, 0 ≤ g j)
    (G : K →L[ℂ] K) (hG : ∀ j, G (b j) = (g j : ℂ) • b j) (L : ℝ)
    (A : ι → K →L[ℂ] K) (hA : ∀ j, A j ∈ Set.centralizer (D : Set (K →L[ℂ] K)))
    (hAL : ∑ j, star (A j) * A j ≤ (L : ℂ) • 1) :
    dominationDefect D Ω G L ≤ 2 * √((∑ j, g j) * ∑ j, ‖(√(g j) : ℂ) • b j - A j Ω‖ ^ 2) := by
  classical
  let η (j : ι) : K := (√(g j) : ℂ) • b j
  let Z := ∑ j, g j
  let e := ∑ j, ‖η j - A j Ω‖ ^ 2
  change dominationDefect D Ω G L ≤ 2 * √(Z * e)
  apply dominationDefect_le_of_forall_effect Ω G L ⟨0, D.zero_mem, le_rfl, zero_le_one⟩
  intro F hFD hF hF₁
  let S := CFC.sqrt F
  have hSD : S ∈ D := D.sqrt_mem_of_finiteDimensional hFD hF
  have hS (x : K) : ‖S x‖ ^ 2 = (⟪x, F x⟫_ℂ).re := norm_sq_sqrt_apply F hF x
  have hc (x : K) : ‖S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hh := (le_def.mp hF₁).re_inner_nonneg_right x
    change 0 ≤ (⟪x, (1 - F) x⟫_ℂ).re at hh
    simpa only [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
      show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x, ← hS, sub_nonneg] using hh
  let u : PiLp 2 (fun _ : ι ↦ K) := WithLp.toLp 2 (fun j ↦ S (η j))
  let v : PiLp 2 (fun _ : ι ↦ K) := WithLp.toLp 2 (fun j ↦ S (A j Ω))
  have hu : ‖u‖ ^ 2 = (LinearMap.trace ℂ K (G ∘L F)).re := by
    rw [trace_mul_eq_sum_weighted_inner b g hg G hG, Complex.re_sum, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl (fun j _ ↦ hS (η j))
  have hv : ‖v‖ ^ 2 ≤ L * (⟪Ω, F Ω⟫_ℂ).re := by
    rw [PiLp.norm_sq_eq_of_L2, ← hS Ω]
    convert (sum_star_mul_self_le_smul_one_iff A L).mp hAL (S Ω) using 1
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun x : K ↦ ‖x‖ ^ 2) (DFunLike.congr_fun (hA j S hSD) Ω)
  have huZ : ‖u‖ ^ 2 ≤ Z := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ (hc (η j)).trans_eq ?_
    simp [η, norm_smul, b.orthonormal.norm_eq_one, Real.sq_sqrt (hg j)]
  have he : ‖u - v‖ ^ 2 ≤ e := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [PiLp.sub_apply, WithLp.ofLp_toLp, map_sub] using hc (η j - A j Ω)
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun j _ ↦ hg j
  rw [← hu]
  by_cases huv : ‖u‖ ≤ ‖v‖
  · have hs : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
    exact (sub_nonpos.mpr (hs.trans hv)).trans (by positivity)
  have hdiff : ‖u‖ - ‖v‖ ≤ √e :=
    (norm_sub_norm_le u v).trans (Real.le_sqrt_of_sq_le he)
  have hsum : ‖u‖ + ‖v‖ ≤ 2 * √Z := by
    linarith [Real.le_sqrt_of_sq_le huZ]
  calc
    _ ≤ ‖u‖ ^ 2 - ‖v‖ ^ 2 := sub_le_sub_left hv _
    _ = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by ring
    _ ≤ √e * (2 * √Z) :=
      mul_le_mul hdiff hsum (by positivity) (Real.sqrt_nonneg _)
    _ = 2 * √(Z * e) := by rw [Real.sqrt_mul hZ]; ring

/-- A linear family in the commutant prepares vectors in the threshold subspace with
the stated operator norm and error bounds. `module: domination-inequality.preparation` -/
theorem exists_linear_preparation (D : StarSubalgebra ℂ (K →L[ℂ] K)) (Ω : K)
    (b : OrthonormalBasis ι ℂ K) (g : ι → ℝ) (hg : ∀ j, 0 ≤ g j)
    (G : K →L[ℂ] K) (hG : ∀ j, G (b j) = (g j : ℂ) • b j) (L : ℝ) (hL : 0 ≤ L)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ A : K →ₗ[ℂ] K →L[ℂ] K, (∀ ξ, A ξ ∈ Set.centralizer (D : Set (K →L[ℂ] K))) ∧
      ∀ ξ ∈ Submodule.span ℂ (b '' {j | γ ≤ g j}),
        ‖A ξ‖ ≤ √(L / γ) * ‖ξ‖ ∧
        ‖A ξ Ω - ξ‖ ≤ √(dominationDefect D Ω G L / γ) * ‖ξ‖ := by
  classical
  obtain ⟨A, hA, hAL, he⟩ := exists_column_le_dominationDefect D Ω b g hg G hG L hL
  let η (j : ι) : K := (√(g j) : ℂ) • b j
  let δ := dominationDefect D Ω G L
  let c (j : ι) : K →ₗ[ℂ] ℂ :=
    if γ ≤ g j then (√(g j) : ℂ)⁻¹ • (innerSL ℂ (b j)).toLinearMap else 0
  have hc (j : ι) (ξ : K) :
      c j ξ = if γ ≤ g j then (√(g j) : ℂ)⁻¹ * ⟪b j, ξ⟫_ℂ else 0 := by
    by_cases hj : γ ≤ g j <;> simp [c, hj, smul_eq_mul]
  have hcoeff (ξ : K) : ∑ j, ‖c j ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 / γ := by
    rw [← b.sum_sq_norm_inner_right ξ, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hc]
    split_ifs with hj
    · have hgj : 0 < g j := hγ.trans_le hj
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, inv_pow, Real.sq_sqrt hgj.le, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hγ hj
    · simp [div_nonneg (sq_nonneg _) hγ.le]
  let R : K →ₗ[ℂ] K := ∑ j, (c j).smulRight (η j)
  have hR : Submodule.span ℂ (b '' {j | γ ≤ g j}) ≤ R.eqLocus LinearMap.id := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change γ ≤ g j at hj
    have hn : (√(g j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (hγ.trans_le hj)).ne'
    change R (b j) = b j
    simp only [R, LinearMap.sum_apply, LinearMap.smulRight_apply, hc,
      orthonormal_iff_ite.mp b.orthonormal]
    rw [Finset.sum_eq_single j]
    · simp only [hj, ite_true, mul_one, η, smul_smul, inv_mul_cancel₀ hn, one_smul]
    · intro k _ hkj
      simp [hkj]
    · simp
  let prep : K →ₗ[ℂ] K →L[ℂ] K := ∑ j, (c j).smulRight (A j)
  have hprep (ξ x : K) : prep ξ x = ∑ j, c j ξ • A j x := by
    simp [prep]
  have hCS (ξ : K) (w : ι → K) :
      ‖∑ j, c j ξ • w j‖ ≤ (‖ξ‖ / √γ) * √(∑ j, ‖w j‖ ^ 2) := calc
    _ ≤ ∑ j, ‖c j ξ‖ * ‖w j‖ := by
      simpa only [norm_smul] using norm_sum_le Finset.univ (fun j ↦ c j ξ • w j)
    _ ≤ √(∑ j, ‖c j ξ‖ ^ 2) * √(∑ j, ‖w j‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hcoeff ξ) |>.trans_eq ?_)
        (Real.sqrt_nonneg _)
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hscale (ξ : K) {q : ℝ} (hq : 0 ≤ q) :
      (‖ξ‖ / √γ) * √q = √(q / γ) * ‖ξ‖ := by
    rw [Real.sqrt_div hq]
    ring
  refine ⟨prep, ?_, ?_⟩
  · intro ξ
    change prep ξ ∈ Subalgebra.centralizer ℂ (D : Set (K →L[ℂ] K))
    rw [show prep ξ = ∑ j, c j ξ • A j by simp [prep]]
    exact Subalgebra.sum_mem _ (fun j _ ↦ SMulMemClass.smul_mem (c j ξ) (hA j))
  · intro ξ hξ
    constructor
    · apply (prep ξ).opNorm_le_bound (by positivity)
      intro x
      rw [hprep]
      calc
        _ ≤ (‖ξ‖ / √γ) * √(∑ j, ‖A j x‖ ^ 2) := hCS ξ _
        _ ≤ (‖ξ‖ / √γ) * √(L * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt ((sum_star_mul_self_le_smul_one_iff A L).mp hAL x)) (by positivity)
        _ = _ := by rw [Real.sqrt_mul hL, Real.sqrt_sq (norm_nonneg x), ← mul_assoc, hscale ξ hL]
    · have hξ' : ∑ j, c j ξ • η j = ξ := by
        simpa [R] using LinearMap.mem_eqLocus.mp (hR hξ)
      have hd : prep ξ Ω - ξ = ∑ j, c j ξ • (A j Ω - η j) := by
        simp only [smul_sub, Finset.sum_sub_distrib, hξ', hprep]
      rw [hd]
      refine (hCS ξ _).trans ?_
      calc
        _ ≤ (‖ξ‖ / √γ) * √δ := by
          apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by positivity)
          simpa only [norm_sub_rev] using he
        _ = _ := hscale ξ (dominationDefect_nonneg D.zero_mem Ω G L)

end CftAnyons
