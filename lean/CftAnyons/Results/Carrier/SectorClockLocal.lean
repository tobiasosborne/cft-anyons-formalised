/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Results.Carrier.SectorClockLocal.Arcs
public import CftAnyons.Results.Carrier.SectorClockLocal.Terms
public import CftAnyons.Results.Carrier.UnusedSector

/-!
# The ring Hamiltonian with charged letters at every puncture

Module `sector-clock-local`. The one-cell and the two-cell term of the ring Hamiltonian with charged
letters are self-adjoint. For orthonormal letters the Hamiltonian commutes with the unused
projections, and states orthogonal to the letters have energy at least `N ^ 108 / 2`, `N = n * R`.
It commutes with the rotation by `R` cells if the energies commute with the shift by `R` sites.

The bounds are proved on the gates (`SectorClockLocal.Certificates`) and carried to the arcs of the
ring (`SectorClockLocal.Arcs`).

## Main results

* `CategoryTheory.Center.sectorTerms_selfAdjoint`: the two terms are self-adjoint.
* `CategoryTheory.Center.sectorHamiltonian_unused`: the unused projections and the lower bound.
* `CategoryTheory.Center.sectorHamiltonian_period`: the period.
-/

@[expose] public section

universe v u

open scoped CategoryTheory.DaggerCategory InnerProductSpace
open CftAnyons CftAnyons.UnitChart

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing

/-- The one-cell term at every cell and the two-cell term of the ring Hamiltonian with charged
letters are self-adjoint, for arbitrary letters and phases and self-adjoint energies.
`module: sector-clock-local.terms` -/
theorem sectorTerms_selfAdjoint {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (h : 2 ≤ n * R)
    (p : Q → ℂ) {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} (hK : ∀ q, IsSelfAdjoint (K q))
    (t : Fin (n * R)) :
    (sectorCellTerm v h K t)† = sectorCellTerm v h K t ∧
      (sectorBondTerm v p)† = sectorBondTerm v p :=
  ⟨dagger_sectorCellTerm v h hK t, dagger_sectorBondTerm v p⟩

section Unused

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
  (z : Center C) (a' X X' : C) [ExactPairing z.1 a'] [ExactPairing X X']
  (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (h : 2 ≤ n * R) (p : Q → ℂ)
  (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
    EuclideanSpace ℂ (Fin (n * R) → Option V))

open Classical in
/-- The Hamiltonian as the sum of its parts, `s = N ^ 2`. -/
private theorem sectorHamiltonian_eq :
    let N : ℝ := (n * R : ℕ)
    let s := N ^ 2
    let c := 2 * (1 - (clockNorm (n * R))⁻¹) - s⁻¹
    let A₁ (j : Fin (n * R)) (S : tensorPow X 1 ⟶ tensorPow X 1) :=
      ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) (j : ℤ) S)
    let A₂ (j : Fin (n * R)) (S : tensorPow X 2 ⟶ tensorPow X 2) :=
      ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℤ) S)
    sectorHamiltonian z a' X X' v h p K = ∑ j : Fin (n * R),
      (s ^ 54 • unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega) (j : ℤ) +
        s ^ 20 • ((2 - s⁻¹) • A₁ j (letterProjection v fun a ↦ a.1.IsMark) - (c / N) • 1) +
          A₁ j (sectorProgramGate v h K j) +
            (s ^ 54 • A₂ j (selectorGate v s⁻¹) + s ^ 20 • A₂ j (sectorHoppingGate v p))) := by
  intro N s c A₁ A₂
  have sub₁ (j : Fin (n * R)) (S S' : tensorPow X 1 ⟶ tensorPow X 1) :
      A₁ j (S - S') = A₁ j S - A₁ j S' :=
    map_sub (AddMonoidHom.mk' (A₁ j) fun S T ↦ congrArg (ringOp a') (arcOp_add ..)) S S'
  have add₁ (j : Fin (n * R)) (S S' : tensorPow X 1 ⟶ tensorPow X 1) :
      A₁ j (S + S') = A₁ j S + A₁ j S' := congrArg (ringOp a') (arcOp_add ..)
  have add₂ (j : Fin (n * R)) (S S' : tensorPow X 2 ⟶ tensorPow X 2) :
      A₂ j (S + S') = A₂ j S + A₂ j S' := congrArg (ringOp a') (arcOp_add ..)
  have smul₁ (j : Fin (n * R)) (r : ℝ) (S : tensorPow X 1 ⟶ tensorPow X 1) :
      A₁ j ((r : ℂ) • S) = r • A₁ j S := congrArg (ringOp a') (arcOp_smul ..)
  have smul₂ (j : Fin (n * R)) (r : ℝ) (S : tensorPow X 2 ⟶ tensorPow X 2) :
      A₂ j ((r : ℂ) • S) = r • A₂ j S := congrArg (ringOp a') (arcOp_smul ..)
  have one₁ (j : Fin (n * R)) : A₁ j (𝟙 _) = 1 := congrArg (ringOp a') (arcOp_id ..)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hP : unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega) (j : ℤ) =
      1 - A₁ j (letterProjection v fun _ ↦ True) := (sub₁ j _ _).trans (congrArg (· - _) (one₁ j))
  rw [hP]
  change A₁ j (sectorCellTerm v h K j) + A₂ j (sectorBondTerm v p) = _
  simp only [sectorCellTerm, sectorBondTerm, add₁, add₂, smul₁, smul₂, sub₁, one₁]
  rfl

end Unused

/-- For orthonormal letters, phases of modulus one and self-adjoint energies the ring Hamiltonian is
self-adjoint and commutes with the commuting unused projections. If the energies have norm at most
`N = n * R`, then states orthogonal to the letters have energy at least `N ^ 108 / 2`.
`module: sector-clock-local.unused` -/
theorem sectorHamiltonian_unused {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v) (h : 2 ≤ n * R)
    {p : Q → ℂ} (hp : ∀ q, ‖p q‖ = 1)
    {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} (hK : ∀ q, IsSelfAdjoint (K q)) :
    let H := sectorHamiltonian z a' X X' v h p K
    let P := unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega)
    IsSelfAdjoint H ∧ (∀ j, IsStarProjection (P j) ∧ Commute H (P j)) ∧
      (∀ i j, Commute (P i) (P j)) ∧
      ((∀ q, ‖K q‖ ≤ (n * R : ℕ)) → ∀ x ∈ (⨅ j, LinearMap.ker (P j).toLinearMap)ᗮ,
        (((n * R : ℕ) : ℝ) ^ 2) ^ 54 / 2 * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re) := by
  classical
  intro H P
  have hP := isStarProjection_unusedSectorAt z hz a' X' hv (show 1 ≤ n * R by omega)
  have hc (i j : ℤ) : Commute (P i) (P j) :=
    commute_unusedSectorAt_one z hz a' X' (show 1 ≤ n * R by omega) i j rfl
  refine ⟨?_, fun j ↦ ⟨hP j, ?_⟩, hc, fun hKN x hx ↦ ?_⟩
  · refine isSelfAdjoint_sum _ fun j _ ↦ .add ?_ ?_
    · exact (star_ringOp_arcOp z hz a' X X' _ _ _).trans
        (congrArg (fun S ↦ ringOp a' (arcOp z X X' _ _ S)) (dagger_sectorCellTerm v h hK j))
    · exact (star_ringOp_arcOp z hz a' X X' _ _ _).trans
        (congrArg (fun S ↦ ringOp a' (arcOp z X X' _ _ S)) (dagger_sectorBondTerm v p))
  · exact .sum_left _ _ _ fun i _ ↦ .add_left
      (commute_unusedSectorAt_one z hz a' X' _ _ j (hv.sectorCellTerm_comm h K i))
      (commute_sectorBondTerm z hz a' X' hv h p _ j)
  have : NeZero (n * R) := ⟨by omega⟩
  set N : ℝ := ((n * R : ℕ) : ℝ) with hN
  have hN2 : 2 ≤ N := Nat.ofNat_le_cast.2 h
  -- finitely many projections have the same common kernel
  have hker : (⨅ j : Fin (n * R), LinearMap.ker (P ((j : ℕ) : ℤ)).toLinearMap) =
      ⨅ j, LinearMap.ker (P j).toLinearMap := by
    refine le_antisymm (le_iInf fun j ↦ ?_) (le_iInf fun j ↦ iInf_le _ _)
    have e : P j = P ((((j : ZMod (n * R)).val : ℕ) : ℤ)) :=
      unusedSectorAt_congr z hz a' X' _ (by simp)
    rw [e]
    exact iInf_le (fun i : Fin (n * R) ↦ LinearMap.ker (P ((i : ℕ) : ℤ)).toLinearMap)
      ⟨_, ZMod.val_lt _⟩
  have h₁ : ‖x‖ ^ 2 ≤ ∑ j : Fin (n * R), (⟪x, P ((j : ℕ) : ℤ) x⟫_ℂ).re := by
    refine (le_re_inner_sum_of_commute (fun j : Fin (n * R) ↦ P ((j : ℕ) : ℤ)) (fun j ↦ hP _)
      (fun i j ↦ hc _ _) x (by rw [hker]; exact hx)).trans_eq ?_
    rw [_root_.sum_apply, inner_sum, map_sum]
    rfl
  have pos {A : RingSpace z a' X (n * R) →L[ℂ] RingSpace z a' X (n * R)} (hA : 0 ≤ A) :
      0 ≤ (⟪x, A x⟫_ℂ).re :=
    (ContinuousLinearMap.nonneg_iff_isPositive.1 hA).re_inner_nonneg_right x
  have low {A : RingSpace z a' X (n * R) →L[ℂ] RingSpace z a' X (n * R)} {r : ℝ} (hA : ‖A‖ ≤ r) :
      -(r * ‖x‖ ^ 2) ≤ (⟪x, A x⟫_ℂ).re := by
    refine (abs_le.1 ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))).1
    calc _ ≤ ‖x‖ * (r * ‖x‖) := by gcongr; exact ContinuousLinearMap.le_of_opNorm_le _ hA x
      _ = _ := by ring
  obtain ⟨hZ, hZ'⟩ := clockNorm_bounds h
  set c := 2 * (1 - (clockNorm (n * R))⁻¹) - (N ^ 2)⁻¹ with hcdef
  have hc1 : c ≤ 1 := by
    have hinv : 1 / 2 ≤ (clockNorm (n * R))⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by linarith) (by linarith)
    have : 0 ≤ (N ^ 2)⁻¹ := by positivity
    linarith
  have hδ : 0 ≤ 2 - (N ^ 2)⁻¹ := by
    have : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith
  have key : ∑ j : Fin (n * R), ((N ^ 2) ^ 54 * (⟪x, P ((j : ℕ) : ℤ) x⟫_ℂ).re -
      ((N ^ 2) ^ 20 * (c / N) + 2 * N ^ 5 + (N ^ 2) ^ 20 * 2) * ‖x‖ ^ 2) ≤ (⟪x, H x⟫_ℂ).re := by
    rw [show H = _ from sectorHamiltonian_eq z a' X X' v h p K, _root_.sum_apply,
      inner_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have m₁ := mul_nonneg hδ (pos (ringOp_arcOp_letterProjection_nonneg z hz a' X'
      (show 1 + (n * R - 1) = n * R by omega) (v := v) (fun a ↦ a.1.IsMark) (j : ℤ)))
    have m₂ := low (norm_ringOp_arcOp_sectorProgramGate_le z hz a' X'
      (show 1 + (n * R - 1) = n * R by omega) hv h hKN j (j : ℤ))
    have m₃ := pos (ringOp_arcOp_selectorGate_nonneg z hz a' X'
      (show 2 + (n * R - 2) = n * R by omega) (v := v) (N ^ 2)⁻¹ (j : ℤ))
    have m₄ := low (norm_ringOp_arcOp_sectorHoppingGate_le z hz a' X'
      (show 2 + (n * R - 2) = n * R by omega) hv hp (j : ℤ))
    have m₁' := mul_nonneg (show 0 ≤ (N ^ 2) ^ 20 by positivity) m₁
    have m₃' := mul_nonneg (show 0 ≤ (N ^ 2) ^ 54 by positivity) m₃
    have m₄' := mul_le_mul_of_nonneg_left m₄ (show 0 ≤ (N ^ 2) ^ 20 by positivity)
    have hx1 : (⟪x, (1 : RingSpace z a' X (n * R) →L[ℂ] RingSpace z a' X (n * R)) x⟫_ℂ).re =
        ‖x‖ ^ 2 := by
      rw [one_apply_eq_self]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) x
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, inner_add_right,
      inner_sub_right, inner_smul_right_eq_smul, Complex.add_re, Complex.sub_re, Complex.smul_re,
      smul_eq_mul, hx1]
    linarith
  refine le_trans ?_ key
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← hN]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (N ^ 2) ^ 54 by positivity)
  have h₃ : N * ((N ^ 2) ^ 20 * (c / N) + 2 * N ^ 5 + (N ^ 2) ^ 20 * 2) ≤ (N ^ 2) ^ 54 / 2 := by
    have e₀ : N * ((N ^ 2) ^ 20 * (c / N) + 2 * N ^ 5 + (N ^ 2) ^ 20 * 2) =
        N ^ 40 * c + 2 * N ^ 6 + 2 * N ^ 41 := by field_simp
    have e₁ : N ^ 40 * c ≤ N ^ 41 := by
      calc N ^ 40 * c ≤ N ^ 40 * N := by gcongr; linarith
        _ = _ := by ring
    have e₂ : N ^ 6 ≤ N ^ 41 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e₃ : 2 ^ 4 * N ^ 41 ≤ N ^ 45 := by
      calc 2 ^ 4 * N ^ 41 ≤ N ^ 4 * N ^ 41 := by gcongr
        _ = _ := by ring
    have e₄ : N ^ 45 ≤ N ^ 108 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e₅ : 0 ≤ N ^ 41 := by positivity
    rw [e₀, show (N ^ 2) ^ 54 = N ^ 108 by ring]
    linarith
  have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖x‖)
  linarith

/-- The ring Hamiltonian commutes with the rotation by `R` cells if every energy commutes with the
shift of the data words by `R` sites. The letters and the phases are arbitrary.
`module: sector-clock-local.period` -/
theorem sectorHamiltonian_period {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (z : Center C) (hz : z.2.IsUnitary) (a' X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (h : 2 ≤ n * R) (p : Q → ℂ)
    {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)}
    (hS : ∀ q x, (wordShift (n * R) (Option V) ^ R) (K q x) =
      K q ((wordShift (n * R) (Option V) ^ R) x)) :
    Commute (ringOp a' (ringRotation z X X' (n * R)).toLinearMap ^ R)
      (sectorHamiltonian z a' X X' v h p K) := by
  let u := ringOp (z := z) a' (ringRotation z X X' (n * R)).toLinearMap
  have hu {k m : ℕ} (hk : k + m = n * R) (S : tensorPow X k ⟶ tensorPow X k) (l : ℕ) (j : ℤ) :
      u ^ l * ringOp a' (arcOp z X X' hk j S) =
        ringOp a' (arcOp z X X' hk (j + l) S) * u ^ l := by
    induction l generalizing j with
    | zero => simp
    | succ l ih =>
      have e : u * ringOp a' (arcOp z X X' hk (j + l) S) =
          ringOp a' (arcOp z X X' hk (j + l + 1) S) * u :=
        (congrArg (ringOp a') (arcOp_add_one_comp z X X' hk (j + l) S)).symm
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, e, mul_assoc, Nat.cast_add_one, add_assoc]
  let σ : Equiv.Perm (Fin (n * R)) := finRotate (n * R) ^ R
  have hσ (j : Fin (n * R)) : (σ j : ℕ) = (j + R) % (n * R) := val_finRotate_pow R j
  have hj {k m : ℕ} (hk : k + m = n * R) (S : tensorPow X k ⟶ tensorPow X k) (j : Fin (n * R)) :
      ringOp a' (arcOp z X X' hk (((j : ℕ) : ℤ) + R) S) =
        ringOp a' (arcOp z X X' hk ((σ j : ℕ) : ℤ) S) := by
    refine congrArg (ringOp a') (arcOp_eq_of_intCast_eq z hz a' X X' hk ?_ S)
    rw [hσ, Int.cast_natCast, ZMod.natCast_mod]
    push_cast
    rfl
  have hT (j : Fin (n * R)) : sectorCellTerm v h K (σ j) = sectorCellTerm v h K j := by
    simp only [sectorCellTerm, sectorProgramGate, fun q ↦ programSite_congr (hS q) (hσ j)]
  change u ^ R * _ = _ * u ^ R
  rw [sectorHamiltonian, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_add, add_mul, hu, hu, hj, hj, hT]

end CategoryTheory.Center
