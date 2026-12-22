import LimA
open ContinuousLinearMap Filter Topology CftAnyons MeasureTheory
open scoped InnerProductSpace
open NormedSpace (exp)
noncomputable section
namespace CftAnyons
variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [∀ k, FiniteDimensional ℂ (K k)]
  {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
  {X : H →L[ℂ] H}
  {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}

private theorem continuous_starAlgHom {𝔄 E : Type*} [CStarAlgebra 𝔄] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun x ↦
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm

private theorem map_exp_smul' {𝔄 E : Type*} [CStarAlgebra 𝔄] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) (a : 𝔄) (z : ℂ) : φ (exp (z • a)) = exp (z • φ a) := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  rw [NormedSpace.map_exp φ (continuous_starAlgHom φ), map_smul]

private theorem norm_exp_I_le {𝔄 : Type*} [CStarAlgebra 𝔄] {a : 𝔄} (ha : IsSelfAdjoint a) (t : ℝ) :
    ‖exp (((t : ℂ) * Complex.I) • a)‖ ≤ 1 := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  have h1 : star (((t : ℂ) * Complex.I) • a) = -(((t : ℂ) * Complex.I) • a) := by
    rw [star_smul, ha.star_eq, ← neg_smul]; congr 1; simp
  have h2 : star (exp (((t : ℂ) * Complex.I) • a)) * exp (((t : ℂ) * Complex.I) • a) = 1 := by
    rw [NormedSpace.star_exp, h1, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, NormedSpace.exp_zero]
  have h3 : ‖exp (((t : ℂ) * Complex.I) • a)‖ * ‖exp (((t : ℂ) * Complex.I) • a)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h2]
    rcases subsingleton_or_nontrivial 𝔄 with h | h
    · rw [Subsingleton.elim (1 : 𝔄) 0, norm_zero]; exact zero_le_one
    · exact CStarRing.norm_one.le
  nlinarith [norm_nonneg (exp (((t : ℂ) * Complex.I) • a))]

private theorem continuous_exp_I {𝔄 : Type*} [CStarAlgebra 𝔄] (a : 𝔄) :
    Continuous fun t : ℝ ↦ exp (((t : ℂ) * Complex.I) • a) := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (by fun_prop)

/-- The weights `g` squeezed to width `η` keep their norm. -/
private theorem weight {g : ℝ → ℂ} (hg : Integrable g) {η : ℝ} (hη : 0 < η) :
    Integrable (fun t ↦ (η : ℂ)⁻¹ * g (t / η)) ∧ ∫ t, ‖(η : ℂ)⁻¹ * g (t / η)‖ = ∫ t, ‖g t‖ := by
  refine ⟨(hg.comp_div hη.ne').const_mul _, ?_⟩
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη.le]
  rw [integral_const_mul, Measure.integral_comp_div (fun t ↦ ‖g t‖) η, abs_of_pos hη, smul_eq_mul,
    inv_mul_cancel_left₀ hη.ne']

/-- `represented`. For a time resolution the represented averages converge strongly to the projection as well. -/
theorem IsVacuumScalingLimit.tendsto_represented_average (Q : IsVacuumScalingLimit L h A X j J σ)
    (hh : ∀ k, IsSelfAdjoint (h k)) {f : ℝ → ℂ} (hf : Integrable f) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hres : IsTimeResolution (fun k ↦ O.π k (h k)) j J f η) :
    ∀ g ∈ ({f, fun t ↦ starRingEnd ℂ (f t)} : Set (ℝ → ℂ)), ∀ ζ : G,
      Tendsto (fun k ↦ σ k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • exp (((t : ℂ) * Complex.I) • h k)) ζ) atTop
        (𝓝 (J (adjoint J.toContinuousLinearMap ζ))) := by
  intro g hg ζ
  have hgi : Integrable g := by
    rcases hg with rfl | rfl
    · exact hf
    · exact (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hf
  set a : ∀ k, O.𝔄 k := fun k ↦ ∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) • exp (((t : ℂ) * Complex.I) • h k)
  have hw (k) := weight hgi (hη k)
  have hint (k) : Integrable (fun t : ℝ ↦ ((η k : ℂ)⁻¹ * g (t / η k)) • exp (((t : ℂ) * Complex.I) • h k)) :=
    (hw k).1.smul_bdd 1 (continuous_exp_I (h k)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ norm_exp_I_le (hh k) t)
  have hna (k) : ‖a k‖ ≤ ∫ t, ‖g t‖ := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (hw k).1.norm (.of_forall fun t ↦ ?_)).trans_eq (hw k).2)
    exact (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_exp_I_le (hh k) t))
  -- the ranges of the inclusions increase to a dense set
  have hproj : Tendsto (fun k ↦ j k (adjoint (j k).toContinuousLinearMap ζ)) atTop (𝓝 ζ) := by
    let U (k : ℕ) : Submodule ℂ G := (j k).range
    have hm : Monotone U := monotone_nat_of_le_succ fun k ↦ by
      rintro _ ⟨ψ, rfl⟩
      exact ⟨S.V k ψ, Q.emb_step k ψ⟩
    let : ∀ k, (U k).HasOrthogonalProjection := fun k ↦ by
      have : CompleteSpace (U k) := (j k).isometry.isUniformInducing.isComplete_range.completeSpace_coe
      infer_instance
    have hd : ⊤ ≤ (⨆ k, U k).topologicalClosure := by
      intro y _
      change y ∈ ((⨆ k, U k).topologicalClosure : Set G)
      rw [Submodule.topologicalClosure_coe]
      exact closure_mono (Set.iUnion_subset fun k ↦ le_iSup U k) (Q.dense_emb y)
    have he (k : ℕ) : j k (adjoint (j k).toContinuousLinearMap ζ) = (U k).starProjection ζ := by
      symm
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨_, rfl⟩ ?_
      rintro _ ⟨u, rfl⟩
      change ⟪ζ - j k (adjoint (j k).toContinuousLinearMap ζ), j k u⟫_ℂ = 0
      rw [inner_sub_left, (j k).inner_map_map, sub_eq_zero]
      exact (adjoint_inner_left (j k).toContinuousLinearMap u ζ).symm
    simpa only [he] using Submodule.starProjection_tendsto_self U hm ζ hd
  have e1 : Tendsto (fun k ↦ σ k (a k) (ζ - j k (adjoint (j k).toContinuousLinearMap ζ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ (∫ t, ‖g t‖) * ‖ζ - j k (adjoint (j k).toContinuousLinearMap ζ)‖)
      (fun k ↦ (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans (hna k)) (norm_nonneg _))) ?_
    simpa using ((tendsto_const_nhds (x := ζ)).sub hproj).norm.const_mul (∫ t, ‖g t‖)
  have h2 := e1.add (hres g hg ζ)
  rw [zero_add] at h2
  refine h2.congr fun k ↦ ?_
  have h3 (φ : K k) : σ k (a k) (j k φ) = j k (∫ t : ℝ, ((η k : ℂ)⁻¹ * g (t / η k)) •
      exp (((t : ℂ) * Complex.I) • O.π k (h k)) φ) := by
    rw [Q.rep_emb]
    congr 1
    let e : O.𝔄 k →L[ℂ] K k := (ContinuousLinearMap.apply ℂ (K k) φ).comp
      ⟨(O.π k).toAlgHom.toLinearMap, continuous_starAlgHom (O.π k)⟩
    change e (a k) = _
    rw [← e.integral_comp_comm (hint k)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change (O.π k (_ • _)) φ = _
    rw [map_smul, map_exp_smul']
    rfl
  rw [map_sub, h3]
  exact sub_add_cancel _ _
#print axioms IsVacuumScalingLimit.tendsto_represented_average
end CftAnyons
