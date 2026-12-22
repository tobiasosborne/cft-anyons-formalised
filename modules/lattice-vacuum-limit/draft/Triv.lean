import LV
open scoped InnerProduct InnerProductSpace Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace
namespace CftAnyons
section Examples

local instance (k : ℕ) : NeZero (2 ^ k) := ⟨pow_ne_zero _ two_ne_zero⟩

private noncomputable abbrev unitBasis (k : ℕ) := spinWordBasis (2 ^ k) 1

private noncomputable abbrev unitCode (k : ℕ) : ℂ →L[ℂ] SpinWords (2 ^ k) 1 :=
  toSpanSingleton ℂ (unitBasis k default)

private theorem inner_unitBasis (k : ℕ) (u v : ZMod (2 ^ k) → Fin 1) :
    ⟪unitBasis k u, unitBasis k v⟫_ℂ = 1 := by
  classical
  rw [orthonormal_iff_ite.mp (unitBasis k).orthonormal, ite_eq_left (Subsingleton.elim u v)]

private theorem unitCode_adjoint_comp (k : ℕ) : (unitCode k)† ∘L unitCode k = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [comp_apply, adjoint_toSpanSingleton, toSpanSingleton_apply,
    innerSL_apply_apply, inner_smul_right, inner_unitBasis, mul_one, one_apply_eq_self]

private theorem unitCode_comp_adjoint (k : ℕ) : unitCode k ∘L (unitCode k)† = 1 := by
  refine wordBasis_ext (b := unitBasis k) ?_
  intro w
  rw [Subsingleton.elim w default]
  simp only [comp_apply, adjoint_toSpanSingleton, innerSL_apply_apply, inner_unitBasis,
    toSpanSingleton_apply, one_smul, one_apply_eq_self]

private noncomputable def unitCircuit (k : ℕ) :
    BinCircuit (2 ^ k) (2 ^ (k + 1)) (by rw [pow_succ, mul_comm])
      (unitBasis k) (unitBasis (k + 1)) 0 0 where
  pair := fun _ _ _ ↦ 1
  hasSum_pair := fun _ a a' ↦ by
    classical
    rw [Subsingleton.elim a a']
    simpa using hasSum_fintype (fun _ : Fin 1 × Fin 1 ↦ (1 : ℂ))
  pairOp := unitCode (k + 1) ∘L (unitCode k)†
  inner_pairOp := fun w w' ↦ by
    simp only [comp_apply, adjoint_toSpanSingleton, innerSL_apply_apply, inner_unitBasis,
      toSpanSingleton_apply, one_smul, Finset.prod_const_one]
  layers := []
  length_layers_le := by simp
  pairwise_disjoint := by simp

private theorem unitCircuit_op_comp_code (k : ℕ) :
    (unitCircuit k).op ∘L unitCode k = unitCode (k + 1) := by
  change (unitCode (k + 1) ∘L (unitCode k)†) ∘L unitCode k = _
  rw [comp_assoc, unitCode_adjoint_comp]
  rfl

private theorem unitShift (k : ℕ) : IsBinShift (unitBasis k) 1 :=
  fun w ↦ congrArg (unitBasis k) (Subsingleton.elim w _)

private noncomputable def unitLift (a : ℂ →L[ℂ] ℂ) (k : ℕ) :
    SpinWords (2 ^ k) 1 →L[ℂ] SpinWords (2 ^ k) 1 :=
  a 1 • 1

private theorem unitLift_supported (J : ProperArc) (a : ℂ →L[ℂ] ℂ) :
    ∀ᶠ k in atTop, ∃ (j : ZMod (2 ^ k)) (r : ℕ) (hr : 0 < r) (hrn : r < 2 ^ k),
      (cellArc (2 ^ k) r j hr hrn).CompactlyInside J ∧
        IsBinSupportedOn (unitBasis k) (cyclicArc (2 ^ k) r j : Set (ZMod (2 ^ k)))
          (unitLift a k) := by
  have hn : Tendsto (fun k : ℕ ↦ (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [exists_cellArc_compactlyInside J hn] with k hk
  obtain ⟨j, r, hr, hrn, hJ⟩ := hk
  exact ⟨j, r, hr, hrn, hJ, IsBinSupportedOn.scalar _⟩

private theorem norm_unitLift_le (a : ℂ →L[ℂ] ℂ) (k : ℕ) : ‖unitLift a k‖ ≤ ‖a‖ := by
  simpa [unitLift, norm_smul] using a.le_opNorm (1 : ℂ)

private theorem unitLift_adjoint (a : ℂ →L[ℂ] ℂ) (k : ℕ) :
    (unitLift a k)† = unitLift (star a) k := by
  have ha : (star a) 1 = star (a 1) := by
    simpa [RCLike.inner_apply, star_eq_adjoint] using (adjoint_inner_right a (1 : ℂ) 1)
  simp [unitLift, ha, ← star_eq_adjoint]

private theorem unitLift_comp_code (a : ℂ →L[ℂ] ℂ) (k : ℕ) :
    unitLift a k ∘L unitCode k = unitCode k ∘L a := by
  apply ContinuousLinearMap.ext
  intro z
  have hz : a z = z * a 1 := by
    simpa using a.map_smul z (1 : ℂ)
  simp only [comp_apply, unitLift, smul_apply, one_apply_eq_self, unitCode,
    toSpanSingleton_apply, hz, smul_smul, mul_comm (a 1) z]

private theorem unitStripUnitary (t : ℝ) : stripUnitary (1 : ℂ →L[ℂ] ℂ) t = 1 := by
  have h := stripUnitary_comp (1 : ℂ →L[ℂ] ℂ) t (exists_stripUnitary _ _)
  rw [cfc_apply_one] at h
  simpa [one_def] using h

private theorem spinExp_smul_zero (k : ℕ) (z : ℂ) :
    exp (z • (0 : SpinWords (2 ^ k) 1 →L[ℂ] SpinWords (2 ^ k) 1)) = 1 := by
  have hz : z • (0 : SpinWords (2 ^ k) 1 →L[ℂ] SpinWords (2 ^ k) 1) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    exact smul_zero z
  rw [hz, NormedSpace.exp_zero]

/-- The trivial net admits a one-letter spin tower with zero spin energy and no gates. -/
noncomputable def trivTower : FiniteSpinTower trivialCircleNet (fun _ ↦ 1) (1 : ℂ →L[ℂ] ℂ) where
  n k := 2 ^ k
  n_succ k := by rw [pow_succ, mul_comm]
  d _ := 1
  d_pos _ := one_pos
  P _ := 1
  isStarProjection _ := IsStarProjection.one _
  P_succ_comp _ := rfl
  tendsto_P _ := tendsto_const_nhds
  P_vacuum _ := rfl
  T := unitCode
  adjoint_comp_T := unitCode_adjoint_comp
  shift _ := 1
  isBinShift k := unitShift k
  shift_comp_T _ := rfl
  K _ := 0
  c k := k
  K_nonneg _ := le_rfl
  K_le k := by
    exact nonneg_iff_isPositive.mpr (isPositive_one.smul_of_nonneg (Nat.cast_nonneg k))
  shift_comp_K _ := by simp
  exp_neg_K k t _ := by
    rw [spinExp_smul_zero, CFC.one_rpow]
    change 1 = unitCode k ∘L (unitCode k)† +
      (Real.exp (-(t * k)) : ℂ) • (1 - unitCode k ∘L (unitCode k)†)
    rw [unitCode_comp_adjoint, sub_self, smul_zero, add_zero]
  exp_K_comp_T k t := by
    change exp (((t : ℂ) * Complex.I) • (0 : SpinWords (2 ^ k) 1 →L[ℂ] SpinWords (2 ^ k) 1))
      ∘L unitCode k = _
    rw [spinExp_smul_zero, unitStripUnitary t]
    rfl
  tendsto_complement t ht := by
    have ht' : Tendsto (fun k : ℕ ↦ t * (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop ht
    simpa only [Nat.cast_one, one_pow, one_mul, Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ht'
  depth := 0
  width := 0
  circuit := unitCircuit
  summable := by
    change Summable (fun k ↦ ‖(unitCircuit k).op ∘L unitCode k - unitCode (k + 1)‖)
    simp [unitCircuit_op_comp_code]
  lift _ _ _ a := unitLift a
  eventually_isBinSupportedOn _ J _ a := unitLift_supported J a
  norm_lift_le _ _ _ a := norm_unitLift_le a
  adjoint_lift _ _ _ a := unitLift_adjoint a
  tendsto_lift _ _ _ a ξ := by
    simp only [← comp_apply, unitLift_comp_code, sub_self, norm_zero, tendsto_const_nhds]

end Examples

theorem trivDyn : NetDynamics trivialCircleNet.vacuum (fun _ ↦ 1) (1 : ℂ →L[ℂ] ℂ) where
  norm_vacuum := trivialCircleNet.vacuum_norm
  nonneg := zero_le_one
  le_one := le_rfl
  injective := Function.injective_id
  apply_vacuum := rfl
  eq_smul_vacuum_of_apply_eq ξ _ := ⟨ξ, by
    change ξ = ξ • trivialMobiusNet.vacuum
    rw [trivialMobiusNet_vacuum, smul_eq_mul, mul_one]⟩
  extendedTraceNorm_rpow_ne_top t _ := by
    rw [CFC.one_rpow, extendedTraceNorm_eq_traceNorm]; exact ENNReal.ofReal_ne_top
  rotation_comp _ := rfl
end CftAnyons
open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
universe v u
/-- All hypotheses of `uniform` hold together: `IsVacuumScalingLimit` and `LatticeVacuumModel` are inhabited. -/
theorem nonvacuous (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ∃ (D D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing D.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P) (T : FiniteSpinTower trivialCircleNet (fun _ ↦ 1) (1 : ℂ →L[ℂ] ℂ))
      (W : LatticeSchedule D.obj.1 T.n T.d T.c) (𝓛 : LatticeVacuumModel D.obj.1 D'.obj.1 T W)
      (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (j : ∀ k, NeutralRing C D.obj.1 (W.size k) →ₗᵢ[ℂ] G) (J : ℂ →ₗᵢ[ℂ] G)
      (σ : ∀ k, StageAlgebra C D.obj.1 (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)),
      IsVacuumScalingLimit 𝓛.loc 𝓛.h trivialCircleNet 1 j J σ := by
  obtain ⟨D, D', P, hP, h⟩ := exists_site_forall_vacuumLimit C
  obtain ⟨T, W, 𝓛, G, i1, i2, i3, j, J, σ, -, -, -, -, Q⟩ := h trivDyn trivialCircleNet_isRotationCovariant
    trivialCircleNet_isHaagDual trivialCircleNet_isInnerContinuous ⟨trivTower⟩
  exact ⟨D, D', P, hP, T, W, 𝓛, G, i1, i2, i3, j, J, σ, Q⟩
#print axioms nonvacuous
