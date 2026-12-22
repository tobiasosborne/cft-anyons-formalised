/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.SparsePrefixSpace
public import CftAnyons.Defs.StageComparison
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TimeResolutionFamily
import CftAnyons.ForMathlib.OperatorExponential
import CftAnyons.Results.Carrier.SparseProgram
import CftAnyons.Results.Fusion.SpinTowerRepad
import CftAnyons.Results.Limits.OutputWords
import CftAnyons.Results.Limits.VectorLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Limits of averages and the band code of a spin tower

The two parts of the time resolution of the lattice models that do not see the rings. Averages of
evolutions that are close to the physical one at late stages converge to the projection onto the
physical space. The code of a spin tower in the sparse prefix space is evolved by the physical time,
and off the code the program is at least the padding.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace CftAnyons

section Limit

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  [∀ k, CompleteSpace (K k)] {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint comparisons of the limit space converge strongly to the adjoint of the embedding. -/
theorem tendsto_adjoint_comparison (T : StageTower K H) {j : ∀ k, K k →ₗᵢ[ℂ] G}
    {J : H →ₗᵢ[ℂ] G}
    (hj : ∀ k ψ, j (k + 1) (T.V k ψ) = j k ψ) (hJ : ∀ ξ, Tendsto (fun k ↦ j k (T.Λ k ξ)) atTop
      (𝓝 (J ξ))) (ζ : G) :
    Tendsto (fun k ↦ adjoint (T.Λ k) (adjoint (j k).toContinuousLinearMap ζ)) atTop
      (𝓝 (adjoint J.toContinuousLinearMap ζ)) := by
  obtain ⟨J', h1, h2⟩ := T.exists_isometry_tendsto j hj
  have hJJ : J' = J := LinearIsometry.ext fun ξ ↦ tendsto_nhds_unique (h1 ξ) (hJ ξ)
  subst hJJ
  let a (k : ℕ) : H →L[ℂ] G := (j k).toContinuousLinearMap ∘L T.Λ k - J'.toContinuousLinearMap ∘L
      (adjoint (T.Λ k) ∘L T.Λ k)
  have ha : Tendsto (fun k ↦ ‖a k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (tendsto_sum_nat_add fun i ↦
      ‖(T.V i).toContinuousLinearMap ∘L T.Λ i - T.Λ (i + 1) ∘L (adjoint (T.Λ i) ∘L T.Λ i)‖)
    have := h2 k k le_rfl
    rw [T.comp_adjoint_comp_self] at this
    refine this.trans (le_of_eq (tsum_congr fun i ↦ ?_))
    rw [add_comm k i]
  have h3 : Tendsto (fun k ↦ adjoint (a k) ζ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ (adjoint (a k)).le_opNorm ζ) ?_
    simpa [LinearIsometryEquiv.norm_map] using ha.mul_const ‖ζ‖
  have h4 := h3.add (T.tendsto_adjoint_comp_self (adjoint J'.toContinuousLinearMap ζ))
  rw [zero_add] at h4
  refine h4.congr fun k ↦ ?_
  simp only [a, map_sub, adjoint_comp, adjoint_adjoint, sub_apply, ContinuousLinearMap.comp_apply,
      sub_add_cancel]

/-- Averages of the strip unitary over vanishing times converge to the identity, also along a
convergent sequence of vectors. -/
theorem tendsto_average_stripUnitary {X : H →L[ℂ] H} (h0 : 0 ≤ X) (h1 : X ≤ 1) (hinj :
    Function.Injective X) {g : ℝ → ℂ}
    (hg : Integrable g) (hg1 : ∫ u, g u = 1) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 :
      Tendsto η atTop (𝓝 0))
    {x : ℕ → H} {ξ : H} (hx : Tendsto x atTop (𝓝 ξ)) :
    Tendsto (fun k ↦ ∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • stripUnitary X t (x k)) atTop (𝓝 ξ) :=
      by
  have hU0 : stripUnitary X 0 ξ = ξ := by
    have hh : stripUnitary X 0 = 1 := by
      have hd := (IsSelfAdjoint.of_nonneg h0).denseRange_of_injective hinj
      have h := stripUnitary_comp X 0 (exists_stripUnitary X 0)
      refine ContinuousLinearMap.ext fun y ↦ ?_
      refine congrFun (hd.equalizer (stripUnitary X 0).continuous (1 : H →L[ℂ] H).continuous
          (funext fun z ↦ ?_)) y
      have h' := DFunLike.congr_fun h z
      change stripUnitary X 0 (X z) = X z
      refine h'.trans ?_
      have : cfc (fun z : ℂ ↦ z) X = X := cfc_id ℂ X (IsSelfAdjoint.of_nonneg h0).isStarNormal
      conv_rhs => rw [← this]
      refine DFunLike.congr_fun (cfc_congr fun w hw ↦ ?_) z
      simp
    rw [hh]; rfl
  have hsub (k) : (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • stripUnitary X t (x k)) =
      ∫ u : ℝ, g u • stripUnitary X (η k * u) (x k) := by
    have h := Measure.integral_comp_div (fun u : ℝ ↦
        (η k : ℂ)⁻¹ • (g u • stripUnitary X (η k * u) (x k))) (η k)
    have h' : (fun t : ℝ ↦ ((η k : ℂ)⁻¹ * g (t / η k)) • stripUnitary X t (x k)) =
        fun t ↦ (η k : ℂ)⁻¹ • (g (t / η k) • stripUnitary X (η k * (t / η k)) (x k)) := by
      funext t; rw [mul_div_cancel₀ t (hη k).ne', smul_smul]
    rw [h', h, integral_smul, abs_of_pos (hη k), ← Complex.coe_smul, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast (hη k).ne'), one_smul]
  simp_rw [hsub]
  have hlim : ξ = ∫ u : ℝ, g u • ξ := by rw [integral_smul_const, hg1, one_smul]
  rw [hlim]
  have hbd : ∃ M, ∀ k, ‖x k‖ ≤ M := by
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto x hx).exists_norm_le
    exact ⟨M, fun k ↦ hM _ ⟨k, rfl⟩⟩
  obtain ⟨M, hM⟩ := hbd
  refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖g u‖ * M) (fun k ↦ ?_)
      (hg.norm.mul_const M)
    (fun k ↦ .of_forall fun u ↦ ?_) (.of_forall fun u ↦ ?_)
  · exact hg.aestronglyMeasurable.smul
      ((continuous_stripUnitary_apply X h0 h1 hinj (x k)).comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable
  · rw [norm_smul, norm_stripUnitary_apply X h0 h1 hinj]
    exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)
  · refine Tendsto.const_smul ?_ _
    have hc : Tendsto (fun k ↦ stripUnitary X (η k * u) ξ) atTop (𝓝 ξ) := by
      have := ((continuous_stripUnitary_apply X h0 h1 hinj ξ).tendsto 0).comp
        (by simpa using hη0.mul_const u : Tendsto (fun k ↦ η k * u) atTop (𝓝 0))
      rwa [hU0] at this
    have hd : Tendsto (fun k ↦ stripUnitary X (η k * u) (x k - ξ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_stripUnitary_apply X h0 h1 hinj]
      exact tendsto_iff_norm_sub_tendsto_zero.1 hx
    simpa [map_sub] using hd.add hc

/-- If the averaged ring evolutions are close to the averaged physical evolution at late stages,
they converge strongly to the projection onto the physical space. -/
theorem tendsto_average_of_late (T : StageTower K H) {j : ∀ k, K k →ₗᵢ[ℂ] G}
    {J : H →ₗᵢ[ℂ] G}
    (hj : ∀ k ψ, j (k + 1) (T.V k ψ) = j k ψ) (hJ : ∀ ξ, Tendsto (fun k ↦ j k (T.Λ k ξ)) atTop
      (𝓝 (J ξ)))
    {X : H →L[ℂ] H} (h0 : 0 ≤ X) (h1 : X ≤ 1) (hinj : Function.Injective X) {g : ℝ → ℂ}
    (hg : Integrable g) (hg1 : ∫ u, g u = 1) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 :
      Tendsto η atTop (𝓝 0))
    (B : ∀ k, K k →L[ℂ] K k)
    (hB : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop, ∀ φ : K k,
      ‖(∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • NormedSpace.exp (((t : ℂ) * Complex.I) • B k) φ) -
        T.Λ k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • stripUnitary X t (adjoint (T.Λ k) φ))‖ ≤ ρ *
          ‖φ‖) (ζ : G) :
    Tendsto (fun k ↦ j k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
      NormedSpace.exp (((t : ℂ) * Complex.I) • B k) (adjoint (j k).toContinuousLinearMap ζ))) atTop
      (𝓝 (J (adjoint J.toContinuousLinearMap ζ))) := by
  set ξ := adjoint J.toContinuousLinearMap ζ
  have hA := tendsto_average_stripUnitary h0 h1 hinj hg hg1 hη hη0 (tendsto_adjoint_comparison T hj
      hJ ζ)
  set y : ℕ → H := fun k ↦ ∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
    stripUnitary X t (adjoint (T.Λ k) (adjoint (j k).toContinuousLinearMap ζ))
  have h2 : Tendsto (fun k ↦ j k (T.Λ k (y k))) atTop (𝓝 (J ξ)) := by
    have h3 : Tendsto (fun k ↦ j k (T.Λ k (y k - ξ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hA)
      rw [LinearIsometry.norm_map]; exact T.norm_Λ_apply_le k _
    simpa [map_sub] using h3.add (hJ ξ)
  refine h2.congr_dist (Metric.tendsto_atTop.2 fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hB (ε / (‖ζ‖ + 1)) (by positivity))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm, ← map_sub,
      LinearIsometry.norm_map]
  refine (hN k hk _).trans_lt ?_
  have hz : ‖adjoint (j k).toContinuousLinearMap ζ‖ ≤ ‖ζ‖ := by
    refine (le_of_opNorm_le _ ((LinearIsometryEquiv.norm_map _ _).trans_le
        (j k).norm_toContinuousLinearMap_le) ζ).trans_eq (one_mul _)
  calc _ ≤ ε / (‖ζ‖ + 1) * ‖ζ‖ := mul_le_mul_of_nonneg_left hz (by positivity)
    _ < ε / (‖ζ‖ + 1) * (‖ζ‖ + 1) := by gcongr; linarith
    _ = ε := by field_simp

end Limit

section Code

open CftAnyons.UnitChart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
  {𝒳 : Type*} [NormedAddCommGroup 𝒳] [InnerProductSpace ℂ 𝒳] [CompleteSpace 𝒳]

/-- The band code of a spin tower in the sparse prefix space, given as the range of an isometry `ι`
of an abstract space: the program evolves the code by the physical time, and off the code it is at
least the padding. -/
theorem FiniteSpinTower.sparse_code (T : FiniteSpinTower A Rot X) (k : ℕ) {R : ℕ} (hR :
    0 < R) (hc : T.c k < (T.n k * R : ℕ))
    (ι : 𝒳 →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (T.n k * R) → Option (Fin (T.d k))))
    (hι : ∀ y, y ∈ sparsePrefixSpace (T.n k) R (Fin (T.d k)) (T.n k * R) ↔ ∃ x, ι x = y) :
    let E : H →L[ℂ] 𝒳 := adjoint ι.toContinuousLinearMap ∘L sparseInsert (T.n k) R (T.d k) ⟨0, hR⟩
        ∘L T.T k
    let Q : 𝒳 →L[ℂ] 𝒳 := adjoint ι.toContinuousLinearMap ∘L programOnData hR (T.K k) ∘L
        ι.toContinuousLinearMap
    IsStarProjection (adjoint E ∘L E) ∧ IsSelfAdjoint Q ∧ (∀ y, ι (Q y) =
      programOnData hR (T.K k) (ι y)) ∧
      (∀ t : ℝ, NormedSpace.exp (((t : ℂ) * Complex.I) • Q) ∘L E = E ∘L stripUnitary X t) ∧
      ∀ x, adjoint E x = 0 → T.c k * ‖x‖ ^ 2 ≤ (⟪x, Q x⟫_ℂ).re := by
  intro E Q
  let _ : CompleteSpace (sparsePrefixSpace (T.n k) R (Fin (T.d k)) (T.n k * R)) :=
      FiniteDimensional.completeSpace ℂ _
  have hK : IsSelfAdjoint (T.K k) := IsSelfAdjoint.of_nonneg (T.K_nonneg k)
  obtain ⟨hI, hIm⟩ := sparseInsert_isometry (d := T.d k) (n := T.n k) (⟨0, hR⟩ : Fin R)
  obtain ⟨hs, hPQ, -, hQI, -⟩ := programOnData_energy (n := T.n k) hR hK
  set I := sparseInsert (T.n k) R (T.d k) ⟨0, hR⟩ with hIdef
  set K' := programOnData hR (T.K k) with hK'
  set V := ι.toContinuousLinearMap with hV
  have hVi (x y : 𝒳) : ⟪V x, V y⟫_ℂ = ⟪x, y⟫_ℂ := ι.inner_map_map x y
  have hpr (y) (hy : y ∈ sparsePrefixSpace (T.n k) R (Fin (T.d k)) (T.n k * R)) : V (adjoint V y) =
      y := by
    obtain ⟨x, rfl⟩ := (hι y).1 hy
    have : adjoint V (V x) = x := ext_inner_right ℂ fun z ↦ by rw [adjoint_inner_left, hVi]
    exact congrArg V this
  have hEc (ξ) : V (E ξ) = I (T.T k ξ) := hpr _ (hIm _)
  have hQc (y : 𝒳) : V (Q y) = K' (V y) := by
    refine hpr _ ?_
    have h := DFunLike.congr_fun hPQ (V y)
    have h' : K' (V y) ∈ sparsePrefixSpace (T.n k) R (Fin (T.d k)) (T.n k * R) :=
        h ▸ SetLike.coe_mem _
    exact h'
  have hEadj (x : 𝒳) : adjoint E x = adjoint (T.T k) (adjoint I (V x)) := by
    refine ext_inner_right ℂ fun ξ ↦ ?_
    rw [adjoint_inner_left, adjoint_inner_left, adjoint_inner_left, ← hEc, hVi]
  have hEE : adjoint E ∘L E = T.P k := by
    rw [← T.adjoint_comp_T k]
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hEadj, hEc, ContinuousLinearMap.comp_apply]
    exact congrArg _ (DFunLike.congr_fun hI (T.T k ξ))
  refine ⟨hEE ▸ T.isStarProjection k, ?_, hQc, fun t ↦ ?_, fun x hx ↦ ?_⟩
  · have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hs)
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y ↦ ?_
    change ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ
    rw [← hVi, ← hVi x, hQc, hQc]
    exact h _ _
  · let E₀ : SpinWords (T.n k) (T.d k) →L[ℂ] 𝒳 := adjoint V ∘L I
    have h1 : Q ∘L E₀ = E₀ ∘L T.K k := by
      refine ContinuousLinearMap.ext fun y ↦ ι.injective ?_
      change V (Q (adjoint V (I y))) = V (adjoint V (I (T.K k y)))
      rw [hQc, hpr _ (hIm _), hpr _ (hIm _)]
      exact DFunLike.congr_fun hQI y
    have h2 := exp_comp_eq_comp_exp (A := ((t : ℂ) * Complex.I) • Q) (B :=
        ((t : ℂ) * Complex.I) • T.K k) (W := E₀)
      (by rw [smul_comp, h1, comp_smul])
    change _ ∘L E₀ ∘L T.T k = (E₀ ∘L T.T k) ∘L _
    rw [← comp_assoc, h2, comp_assoc, T.exp_K_comp_T, comp_assoc]
    rfl
  · set y := adjoint I (V x) with hydef
    have h0 : adjoint (T.T k) y = 0 := by rw [← hEadj]; exact hx
    have hy : T.K k y = (T.c k : ℂ) • y := by
      have h := DFunLike.congr_fun (T.energy_facts k).2.2.2.1 y
      simpa [h0] using h
    have hP : ((sparsePrefixSpace (T.n k) R (Fin (T.d k)) (T.n k * R)).orthogonalProjectionOnto
        (V x) :
        EuclideanSpace ℂ _) = V x :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K :=
        sparsePrefixSpace (T.n k) R (Fin (T.d k)) (T.n k * R)) ⟨V x, (hι _).2 ⟨x, rfl⟩⟩)
    have hQ : K' (V x) = I ((T.c k : ℂ) • y) + ((T.n k * R : ℕ) : ℝ) • (V x - I y) := by
      rw [← hy]
      change I (T.K k y) + ((T.n k * R : ℕ) : ℝ) • (((sparsePrefixSpace (T.n k) R (Fin (T.d k))
        (T.n k * R)).orthogonalProjectionOnto (V x) : EuclideanSpace ℂ _) - I y) = _
      rw [hP]
    have hxy : ⟪V x, I y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y).trans (by norm_cast)
    have hxx : ⟪V x, V x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [hVi]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).trans (by norm_cast)
    have hyx : ‖y‖ ≤ ‖x‖ := by
      have h1 : ‖I‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
        rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self I).2 hI z, one_mul]
      have h2 : ‖adjoint I‖ ≤ 1 := (LinearIsometryEquiv.norm_map _ I).trans_le h1
      have h3 := (adjoint I).le_of_opNorm_le h2 (V x)
      rwa [one_mul, show ‖V x‖ = ‖x‖ from ι.norm_map x] at h3
    have e : (⟪x, Q x⟫_ℂ).re = T.c k * ‖y‖ ^ 2 + (T.n k * R : ℕ) * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
      have hs (r : ℝ) (z : EuclideanSpace ℂ (Fin (T.n k * R) → Option (Fin (T.d k)))) :
          ⟪V x, r • z⟫_ℂ = (r : ℂ) * ⟪V x, z⟫_ℂ := by
        rw [← Complex.coe_smul, inner_smul_right]
      rw [← hVi, hQc, hQ, map_smul, inner_add_right, inner_smul_right, hs, inner_sub_right, hxy,
          hxx]
      norm_cast
    rw [e]
    have h4 : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyx 2
    nlinarith

end Code

end CftAnyons
