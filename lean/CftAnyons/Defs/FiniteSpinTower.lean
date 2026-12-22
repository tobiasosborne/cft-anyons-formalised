/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.CellArcCompact
public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.StripUnitary

/-! # Cyclic vector codes and finite spin towers -/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A shift-covariant sequence of word-space encodings with local refinement circuits
and local observable lifts. `db: cyclic-vector-code` -/
structure CyclicVectorCode (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) where
  /-- The number of bins at each stage. -/
  n : ℕ → ℕ
  [neZero : ∀ k, NeZero (n k)]
  /-- The number of bins doubles under refinement. -/
  n_succ : ∀ k, n (k + 1) = 2 * n k
  /-- The one-bin alphabet at each stage. -/
  β : ℕ → Type
  countable : ∀ k, Countable (β k)
  /-- The word Hilbert space at each stage. -/
  𝒟 : ℕ → Type
  [normedAddCommGroup : ∀ k, NormedAddCommGroup (𝒟 k)]
  [innerProductSpace : ∀ k, InnerProductSpace ℂ (𝒟 k)]
  [completeSpace : ∀ k, CompleteSpace (𝒟 k)]
  /-- The word basis of each stage space. -/
  basis : ∀ k, HilbertBasis (ZMod (n k) → β k) ℂ (𝒟 k)
  /-- The cyclic shift of the bins. -/
  shift : ∀ k, 𝒟 k →L[ℂ] 𝒟 k
  isBinShift : ∀ k, IsBinShift (basis k) (shift k)
  /-- The encoding of the net Hilbert space into the stage word space. -/
  code : ∀ k, H →L[ℂ] 𝒟 k
  adjoint_comp_code : ∀ k, (code k)† ∘L code k = 1
  shift_comp_code : ∀ k, shift k ∘L code k = code k ∘L (R (1 / n k) : H →L[ℂ] H)
  /-- The common depth bound for the refinement circuits. -/
  depth : ℕ
  /-- The common width bound for the gates. -/
  width : ℕ
  /-- The refinement circuit between successive stages. -/
  circuit : ∀ k, BinCircuit (n k) (n (k + 1)) (n_succ k) (basis k) (basis (k + 1)) depth width
  /-- Successive encoded states have summable operator-norm comparison errors. -/
  summable : Summable fun k ↦ ‖(circuit k).op ∘L code k - code (k + 1)‖
  /-- The operator lifting a local observable to the specified collar. -/
  lift : ∀ I J : ProperArc, I.CompactlyInside J → A.algebras I → ∀ k, 𝒟 k →L[ℂ] 𝒟 k
  /-- Eventually the lift is supported on cells compactly inside the collar. -/
  eventually_isBinSupportedOn : ∀ I J h a, ∀ᶠ k in atTop, ∃ (j : ZMod (n k)) (r : ℕ) (hr : 0 < r)
    (hrn : r < n k), (cellArc (n k) r j hr hrn).CompactlyInside J ∧
      IsBinSupportedOn (basis k) (cyclicArc (n k) r j : Set (ZMod (n k))) (lift I J h a k)
  norm_lift_le : ∀ I J h a k, ‖lift I J h a k‖ ≤ ‖(a : H →L[ℂ] H)‖
  /-- Lifting respects adjoints. -/
  adjoint_lift : ∀ I J h a k, (lift I J h a k)† = lift I J h (star a) k
  /-- The lifts approximate the encoded action in operator norm. -/
  tendsto_lift : ∀ I J h a,
    Tendsto (fun k ↦ ‖lift I J h a k ∘L code k - code k ∘L (a : H →L[ℂ] H)‖) atTop (𝓝 0)

attribute [instance] CyclicVectorCode.neZero CyclicVectorCode.normedAddCommGroup
  CyclicVectorCode.innerProductSpace CyclicVectorCode.completeSpace

/-- Finite spin encodings of energy bands with compatible heat, dynamics, refinement,
and local observable lifts. `db: finite-spin-tower` -/
structure FiniteSpinTower (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H) where
  /-- The number of bins at each stage. -/
  n : ℕ → ℕ
  [neZero : ∀ k, NeZero (n k)]
  /-- The number of bins doubles under refinement. -/
  n_succ : ∀ k, n (k + 1) = 2 * n k
  /-- The finite alphabet size at each stage. -/
  d : ℕ → ℕ
  d_pos : ∀ k, 0 < d k
  /-- The energy-band projections on the net Hilbert space. -/
  P : ℕ → H →L[ℂ] H
  isStarProjection : ∀ k, IsStarProjection (P k)
  P_succ_comp : ∀ k, P (k + 1) ∘L P k = P k
  tendsto_P : ∀ ξ, Tendsto (fun k ↦ P k ξ) atTop (𝓝 ξ)
  P_vacuum : ∀ k, P k A.vacuum = A.vacuum
  /-- The finite-stage encoding with initial projection `P`. -/
  T : ∀ k, H →L[ℂ] SpinWords (n k) (d k)
  adjoint_comp_T : ∀ k, (T k)† ∘L T k = P k
  /-- The cyclic shift of the bins. -/
  shift : ∀ k, SpinWords (n k) (d k) →L[ℂ] SpinWords (n k) (d k)
  isBinShift : ∀ k, IsBinShift (spinWordBasis (n k) (d k)) (shift k)
  shift_comp_T : ∀ k, shift k ∘L T k = T k ∘L (R (1 / n k) : H →L[ℂ] H)
  /-- The energy operator on the spin word space. -/
  K : ∀ k, SpinWords (n k) (d k) →L[ℂ] SpinWords (n k) (d k)
  /-- The energy assigned to the complementary spin directions. -/
  c : ℕ → ℝ
  K_nonneg : ∀ k, 0 ≤ K k
  K_le : ∀ k, K k ≤ (c k : ℂ) • 1
  shift_comp_K : ∀ k, shift k ∘L K k = K k ∘L shift k
  /-- The heat on the code and on its complementary directions. -/
  exp_neg_K : ∀ k (t : ℝ), 0 ≤ t → exp (-(t : ℂ) • K k) =
    T k ∘L (X ^ t) ∘L (T k)† + (Real.exp (-(t * c k)) : ℂ) • (1 - T k ∘L (T k)†)
  /-- Spin time evolution intertwines the strip unitary on the code. -/
  exp_K_comp_T : ∀ k (t : ℝ), exp (((t : ℂ) * Complex.I) • K k) ∘L T k = T k ∘L stripUnitary X t
  /-- The complementary heat contribution vanishes. -/
  tendsto_complement : ∀ t : ℝ, 0 < t →
    Tendsto (fun k ↦ (d k : ℝ) ^ n k * Real.exp (-(t * c k))) atTop (𝓝 0)
  /-- The common depth bound for the refinement circuits. -/
  depth : ℕ
  /-- The common width bound for the gates. -/
  width : ℕ
  /-- The refinement circuit between successive stages. -/
  circuit : ∀ k, BinCircuit (n k) (n (k + 1)) (n_succ k) (spinWordBasis (n k) (d k))
    (spinWordBasis (n (k + 1)) (d (k + 1))) depth width
  /-- Successive encodings agree on each retained subspace up to summable errors. -/
  summable : Summable fun k ↦ ‖(circuit k).op ∘L T k - T (k + 1) ∘L P k‖
  /-- The operator lifting a local observable to the specified collar. -/
  lift : ∀ I J : ProperArc, I.CompactlyInside J → A.algebras I → ∀ k,
    SpinWords (n k) (d k) →L[ℂ] SpinWords (n k) (d k)
  /-- Eventually the lift is supported on cells compactly inside the collar. -/
  eventually_isBinSupportedOn : ∀ I J h a, ∀ᶠ k in atTop, ∃ (j : ZMod (n k)) (r : ℕ) (hr : 0 < r)
    (hrn : r < n k), (cellArc (n k) r j hr hrn).CompactlyInside J ∧
      IsBinSupportedOn (spinWordBasis (n k) (d k)) (cyclicArc (n k) r j : Set (ZMod (n k)))
        (lift I J h a k)
  norm_lift_le : ∀ I J h a k, ‖lift I J h a k‖ ≤ ‖(a : H →L[ℂ] H)‖
  /-- Lifting respects adjoints. -/
  adjoint_lift : ∀ I J h a k, (lift I J h a k)† = lift I J h (star a) k
  /-- The lifts approximate the encoded action on each fixed vector. -/
  tendsto_lift : ∀ I J h a ξ,
    Tendsto (fun k ↦ ‖lift I J h a k (T k ξ) - T k ((a : H →L[ℂ] H) ξ)‖) atTop (𝓝 0)

attribute [instance] FiniteSpinTower.neZero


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

/-- The trivial net admits a code with one letter per bin and no gates. -/
noncomputable example : CyclicVectorCode trivialCircleNet (fun _ ↦ 1) where
  n k := 2 ^ k
  n_succ k := by rw [pow_succ, mul_comm]
  β _ := Fin 1
  countable _ := inferInstance
  𝒟 k := SpinWords (2 ^ k) 1
  basis := unitBasis
  shift _ := 1
  isBinShift k := unitShift k
  code := unitCode
  adjoint_comp_code := unitCode_adjoint_comp
  shift_comp_code _ := rfl
  depth := 0
  width := 0
  circuit := unitCircuit
  summable := by simp [unitCircuit_op_comp_code]
  lift _ _ _ a := unitLift a
  eventually_isBinSupportedOn _ J _ a := unitLift_supported J a
  norm_lift_le _ _ _ a := norm_unitLift_le a
  adjoint_lift _ _ _ a := unitLift_adjoint a
  tendsto_lift _ _ _ a := by simp [unitLift_comp_code]

private theorem unitStripUnitary (t : ℝ) : stripUnitary (1 : ℂ →L[ℂ] ℂ) t = 1 := by
  have h := stripUnitary_comp (1 : ℂ →L[ℂ] ℂ) t (exists_stripUnitary _ _)
  rw [cfc_apply_one] at h
  simpa [one_def] using h

private theorem spinExp_smul_zero (k : ℕ) (z : ℂ) :
    exp (z • (0 : SpinWords (2 ^ k) 1 →L[ℂ] SpinWords (2 ^ k) 1)) = 1 := by
  have hz : z • (0 : SpinWords (2 ^ k) 1 →L[ℂ] SpinWords (2 ^ k) 1) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [zero_apply, smul_zero]
  rw [hz, NormedSpace.exp_zero]

private noncomputable def unitSpinTower :
    FiniteSpinTower trivialCircleNet (fun _ ↦ 1) (1 : ℂ →L[ℂ] ℂ) where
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

/-- The trivial net admits a one-letter spin tower with zero spin energy and no gates.
`db: finite-spin-tower` -/
theorem nonempty_finiteSpinTower_trivialCircleNet :
    Nonempty (FiniteSpinTower trivialCircleNet (fun _ ↦ 1) (1 : ℂ →L[ℂ] ℂ)) :=
  ⟨unitSpinTower⟩

end Examples

end CftAnyons
