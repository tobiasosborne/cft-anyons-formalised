/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Results.Carrier.RingClockForm
public import CftAnyons.Results.Carrier.RingClockLocal.Matrices
public import CftAnyons.Results.Carrier.UnitCodeSector
public import CftAnyons.Results.Carrier.UnitSpinLift
public import CftAnyons.Results.Carrier.UnusedSector
public import CftAnyons.Results.Fusion.RingLocality

/-!
# The clock Hamiltonian at every puncture

The clock Hamiltonian of the ring with `N = n * R` blocks is a sum of arc operators, defined at
every object `z` of the centre. For a unitary half-braiding its selector part dominates the sum of
the unused projections, its remainder has a polynomial bound, and it commutes with the rotation by
`R` blocks. So states orthogonal to the letter code have energy at least `N ^ 108 / 2`.

The gate of a positive semidefinite matrix is a positive operator, and the norm of a gate is at most
that of its matrix. The matrices are studied in `RingClockLocal.Matrices`.

## Main results

* `CategoryTheory.Center.ringClockSelector_spec`: the selector is at least `∑ P_j`.
* `CategoryTheory.Center.ringClockRemainder_spec`: the size of the remainder.
* `CategoryTheory.Center.commute_ringRotation_pow_clockHamiltonian`: the period.
* `CategoryTheory.Center.clockHamiltonian_ge_of_unused`: the lower bound off the code.
-/

@[expose] public section

universe v u

open scoped CategoryTheory.DaggerCategory InnerProductSpace ComplexOrder
open CftAnyons CftAnyons.UnitChart Matrix

namespace CategoryTheory

open MonoidalCategory ExactPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

namespace Center

variable (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C) [ExactPairing z.1 a']
  [IsStandard z.1 a'] [ExactPairing B B'] [IsStandard B B']

private noncomputable def arcLin (z : Center C) (B B' : C) [ExactPairing B B'] {k m M : ℕ}
    (h : k + m = M) (j : ℤ) : (tensorPow B k ⟶ tensorPow B k) →ₗ[ℂ]
      ((z.1 ⟶ tensorPow B M) →ₗ[ℂ] (z.1 ⟶ tensorPow B M)) where
  toFun := arcOp z B B' h j
  map_add' := arcOp_add z B B' h j
  map_smul' := fun c T ↦ arcOp_smul z B B' h j T c

include hz in
private theorem adjoint_ringOp_arcOp {k m M : ℕ} (h : k + m = M) (j : ℤ)
    (T : tensorPow B k ⟶ tensorPow B k) :
    star (ringOp a' (arcOp z B B' h j T)) = ringOp a' (arcOp z B B' h j T†) := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact traceForm_arcOp z hz a' B B' h j T f g

include hz in
/-- The gate of a positive semidefinite matrix is a positive operator. -/
private theorem ringOp_arcOp_wordGate_nonneg {I : Type*} [Fintype I] (b : I → (𝟙_ C ⟶ B))
    {k m M : ℕ} (h : k + m = M) (j : ℤ) {t : Matrix (Fin k → I) (Fin k → I) ℂ}
    (ht : t.PosSemidef) : 0 ≤ ringOp a' (arcOp z B B' h j (wordGate b k t)) := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a : Matrix (Fin k → I) (Fin k → I) ℂ, t = aᴴ * a := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 ht)
  let c (r : Fin k → I) : 𝟙_ C ⟶ tensorPow B k := ∑ q, a r q • unitWord b k q
  have hc : wordGate b k (aᴴ * a) = ∑ r, (c r)† ≫ c r := by
    simp only [wordGate, c, Matrix.mul_apply, Matrix.conjTranspose_apply, DaggerCategory.dagger_sum,
      DaggerLinear.dagger_smul, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
      Linear.comp_smul, Finset.sum_smul, Finset.smul_sum, smul_smul]
    refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by rw [mul_comm]
  choose g hg using fun r ↦ DaggerPositive.exists_end_comp_dagger_eq (c r)†
  have hsum : ringOp a' (arcOp z B B' h j (wordGate b k (aᴴ * a))) =
      ∑ r, star (ringOp a' (arcOp z B B' h j (g r))) * ringOp a' (arcOp z B B' h j (g r)) := by
    rw [hc]
    refine ((congrArg (ringOp a') (map_sum (arcLin z B B' h j) _ _)).trans
      (ringOp_sum a' _ _)).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [adjoint_ringOp_arcOp z hz]
    have e : (c r)† ≫ c r = g r ≫ (g r)† := by
      rw [hg r, DaggerCategory.dagger_dagger]
    exact (congrArg (fun T ↦ ringOp a' (arcOp z B B' h j T)) e).trans
      (congrArg (ringOp a') (arcOp_comp ..))
  rw [hsum]
  exact Finset.sum_nonneg fun r _ ↦ star_mul_self_nonneg _

include hz in
private theorem isSelfAdjoint_wordGate {I : Type*} [Fintype I] (b : I → (𝟙_ C ⟶ B))
    {k m M : ℕ} (h : k + m = M) (j : ℤ) {t : Matrix (Fin k → I) (Fin k → I) ℂ}
    (ht : t.IsHermitian) : IsSelfAdjoint (ringOp a' (arcOp z B B' h j (wordGate b k t))) := by
  refine (adjoint_ringOp_arcOp z hz a' B B' h j _).trans ?_
  exact congrArg (fun T ↦ ringOp a' (arcOp z B B' h j T)) ((dagger_wordLift b k t).trans
    (congrArg (wordGate b k) ht.eq))

include hz in
private theorem commute_wordGate {I : Type*} [Fintype I] {b : I → (𝟙_ C ⟶ B)}
    (hb : IsUnitCopies b) {k m M : ℕ} (h : k + m = M) (h₁ : 1 ≤ M) (i j : ℤ)
    (t : Matrix (Fin k → I) (Fin k → I) ℂ) :
    Commute (ringOp a' (arcOp z B B' h i (wordGate b k t))) (unusedAt z a' B B' b h₁ j) := by
  have e := unitCode_gate z hz a' B B' hb h (show 1 + (M - 1) = M by lia) t 0 i j
  rw [zero_smul, add_zero] at e
  exact e

include hz in
private theorem unusedAt_congr {I : Type*} [Fintype I] (b : I → (𝟙_ C ⟶ B)) {M : ℕ} (h : 1 ≤ M)
    {i j : ℤ} (hij : (i : ZMod M) = j) : unusedAt z a' B B' b h i = unusedAt z a' B B' b h j :=
  congrArg (ringOp a') (arcOp_eq_of_intCast_eq z hz a' B B' _ hij _)

omit [IsStandard z.1 a'] [IsStandard B B'] in
private theorem ringOp_ringHamiltonian {k m M : ℕ} (h : k + m = M)
    (T : tensorPow B k ⟶ tensorPow B k) :
    ringOp a' (ringHamiltonian z B B' h T) =
      ∑ j : Fin M, ringOp a' (arcOp z B B' h ((j : ℕ) : ℤ) T) := by
  rw [ringHamiltonian, ringOp_sum, Finset.sum_range]

/-- The clock selector of the ring is self-adjoint, commutes with the unused projections and
dominates their sum. `module: ring-clock-local.selector` -/
theorem ringClockSelector_spec {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing B B'] [IsStandard B B'] {n R : ℕ} {V : Type*} [Fintype V]
    {b : Letter n R V → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R) :
    let S := ringClockSelector z a' B B' b h
    IsSelfAdjoint S ∧ (∀ j, Commute S (unusedAt z a' B B' b (by omega) j)) ∧
      ∑ j : Fin (n * R), unusedAt z a' B B' b (show 1 ≤ n * R by omega) (j : ℤ) ≤ S := by
  intro S
  obtain ⟨hP, hc, -⟩ := unitCode_sector z hz a' B B' hb (show 1 + (n * R - 1) = n * R by omega)
  have hS : S = ∑ j : Fin (n * R), unusedAt z a' B B' b (show 1 ≤ n * R by omega) (j : ℤ) +
      ∑ j : Fin (n * R), ringOp a' (arcOp z B B' (show 2 + (n * R - 2) = n * R by omega)
        ((j : ℕ) : ℤ) (wordGate b 2 (selectorPair (((n * R : ℕ) : ℝ) ^ 2)⁻¹))) :=
    congrArg (_ + ·) (ringOp_ringHamiltonian z a' B B' _ _)
  have hpos : 0 ≤ ∑ j : Fin (n * R), ringOp a' (arcOp z B B'
      (show 2 + (n * R - 2) = n * R by omega) ((j : ℕ) : ℤ)
        (wordGate b 2 (selectorPair (((n * R : ℕ) : ℝ) ^ 2)⁻¹))) :=
    Finset.sum_nonneg fun j _ ↦
      ringOp_arcOp_wordGate_nonneg z hz a' B B' b _ _ (selectorPair_posSemidef _)
  rw [hS]
  refine ⟨.add (isSelfAdjoint_sum _ fun j _ ↦ (hP j).isSelfAdjoint) (.of_nonneg hpos), fun j ↦ ?_,
    le_add_of_nonneg_right hpos⟩
  exact .add_left (.sum_left _ _ _ fun i _ ↦ hc i j)
    (.sum_left _ _ _ fun i _ ↦ commute_wordGate z hz a' B B' hb _ _ _ j _)

/-- The hopping and program part is self-adjoint, commutes with the unused projections and has norm
at most `8 N s ^ 20 + 4 N ^ 6`, `s = N ^ 2`. `module: ring-clock-local.remainder` -/
theorem ringClockRemainder_spec {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing B B'] [IsStandard B B'] {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {b : Letter n R V → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    {K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} (hK : IsSelfAdjoint K) :
    let X := ringClockRemainder z a' B B' b h K
    IsSelfAdjoint X ∧ (∀ j, Commute X (unusedAt z a' B B' b (by omega) j)) ∧
      (‖K‖ ≤ (n * R : ℕ) →
        ‖X‖ ≤ 8 * (n * R : ℕ) * (((n * R : ℕ) : ℝ) ^ 2) ^ 20 + 4 * ((n * R : ℕ) : ℝ) ^ 6) := by
  classical
  intro X
  let G₁ (j : Fin (n * R)) := ringOp a' (arcOp z B B' (show 1 + (n * R - 1) = n * R by omega)
    ((j : ℕ) : ℤ) (wordGate b 1 markSite))
  let G₂ (j : Fin (n * R)) := ringOp a' (arcOp z B B' (show 2 + (n * R - 2) = n * R by omega)
    ((j : ℕ) : ℤ) (wordGate b 2 hoppingPair))
  let G₃ (j : Fin (n * R)) := ringOp a' (arcOp z B B' (show 1 + (n * R - 1) = n * R by omega)
    ((j : ℕ) : ℤ) (wordGate b 1 (programSite K j)))
  let c : ℝ := 2 * (1 - (clockNorm (n * R))⁻¹) - (((n * R : ℕ) : ℝ) ^ 2)⁻¹
  have hX : X = (((n * R : ℕ) : ℝ) ^ 2) ^ 20 • (∑ j, G₁ j + ∑ j, G₂ j - c • 1) + ∑ j, G₃ j := by
    simp only [X, ringClockRemainder, ringOp_ringHamiltonian]
    rfl
  rw [hX]
  refine ⟨?_, fun j ↦ ?_, fun hKN ↦ ?_⟩
  · refine .add (.smul (.all _) (.sub (.add ?_ ?_) (.smul (.all _) (.one _)))) ?_
    · exact isSelfAdjoint_sum _ fun j _ ↦
        isSelfAdjoint_wordGate z hz a' B B' b _ _ markSite_isHermitian
    · exact isSelfAdjoint_sum _ fun j _ ↦
        isSelfAdjoint_wordGate z hz a' B B' b _ _ hoppingPair_isHermitian
    · exact isSelfAdjoint_sum _ fun j _ ↦
        isSelfAdjoint_wordGate z hz a' B B' b _ _ (programSite_isHermitian hK j)
  · refine .add_left (.smul_left (.sub_left (.add_left ?_ ?_) (.smul_left (.one_left _) _)) _) ?_
    all_goals exact .sum_left _ _ _ fun i _ ↦ commute_wordGate z hz a' B B' hb _ _ _ j _
  · set N : ℝ := ((n * R : ℕ) : ℝ) with hN
    have hN2 : 2 ≤ N := Nat.ofNat_le_cast.2 h
    obtain ⟨hZ, hZ'⟩ := clockNorm_bounds h
    have h₁ : ‖∑ j, G₁ j‖ ≤ N * 2 := by
      refine (norm_sum_le_of_le _ (n := fun _ ↦ (2 : ℝ)) fun j _ ↦ ?_).trans (by simp [hN])
      exact (norm_ringOp_arcOp_wordLift_le z hz a' B B' hb _ _ _).trans norm_markSite_le
    have h₂ : ‖∑ j, G₂ j‖ ≤ N * 1 := by
      refine (norm_sum_le_of_le _ (n := fun _ ↦ (1 : ℝ)) fun j _ ↦ ?_).trans (by simp [hN])
      exact (norm_ringOp_arcOp_wordLift_le z hz a' B B' hb _ _ _).trans norm_hoppingPair_le
    have h₃ : ‖∑ j, G₃ j‖ ≤ N * (2 * N ^ 5) := by
      refine (norm_sum_le_of_le _ (n := fun _ ↦ 2 * N ^ 5) fun j _ ↦ ?_).trans (by simp [hN])
      refine (norm_ringOp_arcOp_wordLift_le z hz a' B B' hb _ _ _).trans
        ((norm_programSite_le K j).trans ?_)
      calc _ ≤ 2 / ((N ^ 2)⁻¹) ^ 2 * N := by gcongr; linarith
        _ = 2 * N ^ 5 := by field_simp
    have hc : ‖c • (1 : RingSpace z a' B (n * R) →L[ℂ] RingSpace z a' B (n * R))‖ ≤ 1 := by
      have hinv : (clockNorm (n * R))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ
      have hinv' : 1 / 2 ≤ (clockNorm (n * R))⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (by linarith) (by linarith)
      have hδ : 0 ≤ (N ^ 2)⁻¹ := by positivity
      have hδ' : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      have hc' : |c| ≤ 1 := abs_le.2 ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hc' ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    have hs : 0 ≤ (N ^ 2) ^ 20 := by positivity
    calc _ ≤ ‖(N ^ 2) ^ 20 • (∑ j, G₁ j + ∑ j, G₂ j - c • 1)‖ + ‖∑ j, G₃ j‖ := norm_add_le _ _
      _ ≤ (N ^ 2) ^ 20 * (N * 2 + N * 1 + 1) + N * (2 * N ^ 5) := by
        rw [norm_smul, Real.norm_of_nonneg hs]
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) hc)
      _ ≤ (N ^ 2) ^ 20 * (8 * N) + N * (4 * N ^ 5) := by gcongr <;> linarith
      _ = _ := by ring

/-- The clock Hamiltonian of the ring commutes with the rotation by `R` blocks if the program
commutes with the shift by `R` sites. `module: ring-clock-local.period` -/
theorem commute_ringRotation_pow_clockHamiltonian {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing B B'] [IsStandard B B'] {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (b : Letter n R V → (𝟙_ C ⟶ B)) (h : 2 ≤ n * R)
    {K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)}
    (hS : ∀ v, (wordShift (n * R) (Option V) ^ R) (K v) =
      K ((wordShift (n * R) (Option V) ^ R) v)) :
    Commute (ringOp a' (ringRotation z B B' (n * R)).toLinearMap ^ R)
      (clockHamiltonian z a' B B' b h K) := by
  let u := ringOp (z := z) a' (ringRotation z B B' (n * R)).toLinearMap
  have hu {k m : ℕ} (hk : k + m = n * R) (T : tensorPow B k ⟶ tensorPow B k) (l : ℕ) (j : ℤ) :
      u ^ l * ringOp a' (arcOp z B B' hk j T) =
        ringOp a' (arcOp z B B' hk (j + l) T) * u ^ l := by
    induction l generalizing j with
    | zero => simp
    | succ l ih =>
      have e : u * ringOp a' (arcOp z B B' hk (j + l) T) =
          ringOp a' (arcOp z B B' hk (j + l + 1) T) * u :=
        (congrArg (ringOp a') (arcOp_add_one_comp z B B' hk (j + l) T)).symm
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, e, mul_assoc, Nat.cast_add_one, add_assoc]
  let σ : Equiv.Perm (Fin (n * R)) := finRotate (n * R) ^ R
  have hσ (j : Fin (n * R)) : (σ j : ℕ) = (j + R) % (n * R) := val_finRotate_pow R j
  have hj {k m : ℕ} (hk : k + m = n * R) (T : tensorPow B k ⟶ tensorPow B k) (j : Fin (n * R)) :
      ringOp a' (arcOp z B B' hk (((j : ℕ) : ℤ) + R) T) =
        ringOp a' (arcOp z B B' hk ((σ j : ℕ) : ℤ) T) := by
    refine congrArg (ringOp a') (arcOp_eq_of_intCast_eq z hz a' B B' hk ?_ T)
    rw [hσ, Int.cast_natCast, ZMod.natCast_mod]
    push_cast
    rfl
  have hT (j : Fin (n * R)) : clockSiteTerm b K (σ j) = clockSiteTerm b K j := by
    simp only [clockSiteTerm, programSite_congr hS (hσ j)]
  change u ^ R * _ = _ * u ^ R
  rw [clockHamiltonian, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_add, add_mul, hu, hu, hj, hj, hT]

/-- States orthogonal to the letter code have energy at least `s ^ 54 / 2`, `s = N ^ 2`.
`module: ring-clock-local.bound` -/
theorem clockHamiltonian_ge_of_unused {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing B B'] [IsStandard B B'] {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {b : Letter n R V → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    {K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} (hK : IsSelfAdjoint K)
    (hKN : ‖K‖ ≤ (n * R : ℕ)) :
    let N : ℝ := (n * R : ℕ)
    let P : ℤ → RingSpace z a' B (n * R) →L[ℂ] RingSpace z a' B (n * R) :=
      fun j ↦ unusedAt z a' B B' b (show 1 ≤ n * R by omega) j
    ∀ x ∈ (⨅ j, LinearMap.ker (P j : RingSpace z a' B (n * R) →ₗ[ℂ] RingSpace z a' B (n * R)))ᗮ,
      (N ^ 2) ^ 54 / 2 * ‖x‖ ^ 2 ≤ (⟪x, clockHamiltonian z a' B B' b h K x⟫_ℂ).re := by
  intro N P x hx
  have : NeZero (n * R) := ⟨by omega⟩
  obtain ⟨hP, hc, -⟩ := unitCode_sector z hz a' B B' hb (show 1 + (n * R - 1) = n * R by omega)
  obtain ⟨-, -, hle⟩ := ringClockSelector_spec z hz a' B B' hb h
  obtain ⟨-, -, hX⟩ := ringClockRemainder_spec z hz a' B B' hb h hK
  -- finitely many projections have the same common kernel
  have hker : (⨅ j : Fin (n * R), LinearMap.ker (P ((j : ℕ) : ℤ) :
      RingSpace z a' B (n * R) →ₗ[ℂ] RingSpace z a' B (n * R))) =
        ⨅ j, LinearMap.ker (P j : RingSpace z a' B (n * R) →ₗ[ℂ] RingSpace z a' B (n * R)) := by
    refine le_antisymm (le_iInf fun j ↦ ?_) (le_iInf fun j ↦ iInf_le _ _)
    have e : P j = P ((((j : ZMod (n * R)).val : ℕ) : ℤ)) :=
      unusedAt_congr z hz a' B B' b _ (by simp)
    rw [e]
    exact iInf_le (fun i : Fin (n * R) ↦ LinearMap.ker (P ((i : ℕ) : ℤ) :
      RingSpace z a' B (n * R) →ₗ[ℂ] RingSpace z a' B (n * R))) ⟨_, ZMod.val_lt _⟩
  have h₁ : ‖x‖ ^ 2 ≤ (⟪x, ringClockSelector z a' B B' b h x⟫_ℂ).re := by
    refine (le_re_inner_sum_of_commute (fun j : Fin (n * R) ↦ P ((j : ℕ) : ℤ)) (fun j ↦ hP _)
      (fun i j ↦ hc _ _) x (by rw [hker]; exact hx)).trans ?_
    have := (ContinuousLinearMap.le_def.1 hle).re_inner_nonneg_right x
    rw [_root_.sub_apply, inner_sub_right, map_sub] at this
    exact sub_nonneg.1 this
  have h₂ : -(8 * N * (N ^ 2) ^ 20 + 4 * N ^ 6) * ‖x‖ ^ 2 ≤
      (⟪x, ringClockRemainder z a' B B' b h K x⟫_ℂ).re := by
    have e : ‖⟪x, ringClockRemainder z a' B B' b h K x⟫_ℂ‖ ≤
        (8 * N * (N ^ 2) ^ 20 + 4 * N ^ 6) * ‖x‖ ^ 2 := by
      refine (norm_inner_le_norm _ _).trans ?_
      calc _ ≤ ‖x‖ * ((8 * N * (N ^ 2) ^ 20 + 4 * N ^ 6) * ‖x‖) := by
            gcongr
            exact ContinuousLinearMap.le_of_opNorm_le _ (hX hKN) x
        _ = _ := by ring
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans e)).1
    linarith
  have hN2 : 2 ≤ N := Nat.ofNat_le_cast.2 h
  have h₃ : 8 * N * (N ^ 2) ^ 20 + 4 * N ^ 6 ≤ (N ^ 2) ^ 54 / 2 := by
    have e₁ : N ^ 6 ≤ N ^ 41 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e₂ : 2 ^ 5 * N ^ 41 ≤ N ^ 46 := by
      calc 2 ^ 5 * N ^ 41 ≤ N ^ 5 * N ^ 41 := by gcongr
        _ = _ := by ring
    have e₃ : N ^ 46 ≤ N ^ 108 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e₄ : 0 ≤ N ^ 41 := by positivity
    rw [show (N ^ 2) ^ 54 = N ^ 108 by ring, show 8 * N * (N ^ 2) ^ 20 = 8 * N ^ 41 by ring]
    linarith
  rw [clockHamiltonian_eq, _root_.add_apply, _root_.smul_apply,
    inner_add_right, inner_smul_right_eq_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
  have h₄ : (N ^ 2) ^ 54 * ‖x‖ ^ 2 ≤
      (N ^ 2) ^ 54 * (⟪x, ringClockSelector z a' B B' b h x⟫_ℂ).re := by gcongr
  have h₅ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖x‖)
  linarith

-- With one more unit copy `b' none` beside the letters, every nonzero `f : z ⟶ 𝟙` gives a nonzero
-- state orthogonal to the letter code: all blocks carry the extra copy.
example (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing B B'] [IsStandard B B'] {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {b' : Option (Letter n R V) → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b') (h : 2 ≤ n * R)
    (f : z.1 ⟶ 𝟙_ C) (hf : f ≠ 0) :
    let x : RingSpace z a' B (n * R) := f ≫ unitWord b' (n * R) fun _ ↦ none
    x ≠ 0 ∧ (((n * R : ℕ) : ℝ) ^ 2) ^ 54 / 2 * ‖x‖ ^ 2 ≤
      (⟪x, clockHamiltonian z a' B B' (fun l ↦ b' (some l)) h 1 x⟫_ℂ).re := by
  classical
  intro x
  have hx : x ≠ 0 := by
    intro h0
    refine hf ((traceForm_self_eq_zero_iff (X := z.1) a').1 ?_)
    refine Eq.trans ?_ ((traceForm_self_eq_zero_iff (X := z.1) a').2 h0)
    exact ((traceForm_comp_unitWord z a' hb _ f f _ _).trans (ite_eq_left rfl)).symm
  have hsome : ∀ (M : ℕ) (w : Fin M → Letter n R V),
      unitWord (fun l ↦ b' (some l)) M w = unitWord b' M (some ∘ w) := by
    intro M
    induction M with
    | zero => exact fun _ ↦ rfl
    | succ M ih => exact fun w ↦ by rw [unitWord_succ, unitWord_succ, ih]; rfl
  have hb₁ : IsUnitCopies fun l ↦ b' (some l) :=
    ⟨fun l ↦ hb.1 _, fun l m hlm ↦ hb.2 _ _ fun e ↦ hlm (Option.some_injective _ e)⟩
  refine ⟨hx, clockHamiltonian_ge_of_unused z hz a' B B' hb₁ h (.one _)
    (ContinuousLinearMap.norm_id_le.trans (Nat.one_le_cast.2 (by omega))) x ?_⟩
  obtain ⟨-, -, hker⟩ := unitCode_sector z hz a' B B' hb₁ (show 1 + (n * R - 1) = n * R by omega)
  refine (Submodule.mem_orthogonal _ _).2 fun y hy ↦ ?_
  replace hy := hker.le hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, w, rfl⟩ := hy
    rw [hsome]
    refine (traceForm_comp_unitWord z a' hb _ g f _ _).trans (ite_eq_right fun e ↦ ?_)
    exact absurd (congrFun e ⟨0, by omega⟩) (by simp)
  | zero => exact inner_zero_left _
  | add y y' _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
  | smul c y _ h₁ => rw [inner_smul_left, h₁, mul_zero]

end Center

end CategoryTheory
