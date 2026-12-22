/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.RingClockFamily.Code
public import CftAnyons.Results.Carrier.RingClockLocal
public import CftAnyons.Results.Limits.AllPunctureBound

/-!
# The clock Hamiltonian of the ring is bounded below at every puncture

A lower bound of the clock Hamiltonian on words holds on the letter code of every ring. Off the code
the unused penalty wins.
-/

@[expose] public section

universe v u

open CftAnyons CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing ContinuousLinearMap

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
  {B : C} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {b : Letter n R V → (𝟙_ C ⟶ B)}
  {K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V)}

/-- The clock Hamiltonian of the ring is self-adjoint and commutes with the unused projections.
Auxiliary to `module: ring-clock-family.lower`. -/
theorem clockHamiltonian_isSelfAdjoint_and_commute (z : Center C) (hz : z.2.IsUnitary)
    (a' B' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing B B'] [IsStandard B B']
    (hb : IsUnitCopies b) (h : 2 ≤ n * R) (hK : IsSelfAdjoint K) :
    IsSelfAdjoint (clockHamiltonian z a' B B' b h K) ∧
      ∀ j, Commute (clockHamiltonian z a' B B' b h K)
        (unusedAt z a' B B' b (show 1 ≤ n * R by omega) j) := by
  obtain ⟨hS, hSc, -⟩ := ringClockSelector_spec z hz a' B B' hb h
  obtain ⟨hX, hXc, -⟩ := ringClockRemainder_spec z hz a' B B' hb h hK
  rw [clockHamiltonian_eq]
  exact ⟨((IsSelfAdjoint.all _).smul hS).add hX, fun j ↦ ((hSc j).smul_left _).add_left (hXc j)⟩

/-- A lower bound of the clock Hamiltonian on words is one for the clock Hamiltonian of the ring at
every puncture, up to half the unused penalty. `module: ring-clock-family.lower` -/
theorem min_mul_norm_sq_le_clockHamiltonian {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing B B'] [IsStandard B B'] {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {b : Letter n R V → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    {K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)}
    (hK : IsSelfAdjoint K) (hKN : ‖K‖ ≤ (n * R : ℕ)) {lam : ℝ}
    (hlam : ∀ x : Words n R V, lam * ‖x‖ ^ 2 ≤ (⟪x, wordHamiltonian K x⟫_ℂ).re)
    (x : RingSpace z a' B (n * R)) :
    min lam ((((n * R : ℕ) : ℝ) ^ 2) ^ 54 / 2) * ‖x‖ ^ 2 ≤
      (⟪x, clockHamiltonian z a' B B' b h K x⟫_ℂ).re := by
  classical
  obtain ⟨hH, hHc⟩ := clockHamiltonian_isSelfAdjoint_and_commute z hz a' B' hb h hK
  obtain ⟨E, hE⟩ := exists_orthonormalBasis_words n R V
  let H := clockHamiltonian z a' B B' b h K
  let P (j : ℤ) := unusedAt z a' B B' b (show 1 ≤ n * R by omega) j
  let L : Submodule ℂ (RingSpace z a' B (n * R)) :=
    ⨅ j, LinearMap.ker (P j : RingSpace z a' B (n * R) →ₗ[ℂ] RingSpace z a' B (n * R))
  have hinv : ∀ x ∈ L, H x ∈ L := by
    intro x hx
    rw [Submodule.mem_iInf] at hx ⊢
    intro j
    have h₁ : P j x = 0 := hx j
    change P j (H x) = 0
    rw [← mul_apply_eq_comp, ← (hHc j).eq, mul_apply_eq_comp, h₁, map_zero]
  refine min_mul_norm_sq_le_re_inner z hz a' B B' hb (show 1 + (n * R - 1) = n * R by omega) H
    (fun u w ↦ ⟪E w, wordHamiltonian K (E u)⟫_ℂ) lam _ hinv (fun x hx ↦ ?_) (fun f u ↦ ?_)
    (fun a ↦ ?_) (clockHamiltonian_ge_of_unused z hz a' B B' hb h hK hKN) x
  · refine (Submodule.mem_orthogonal _ _).2 fun y hy ↦ ?_
    have hH' : adjoint H = H := hH.adjoint_eq
    rw [← hH', adjoint_inner_right]
    exact (Submodule.mem_orthogonal _ _).1 hx _ (hinv y hy)
  · simp only [hE]
    exact clockHamiltonian_comp_unitWord z hz a' B B' hb h K f u
  · let v : Words n R V := ∑ u, a u • E u
    have h₁ : ‖v‖ ^ 2 = ∑ u, ‖a u‖ ^ 2 := by
      rw [← E.sum_sq_norm_inner_right v]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [E.orthonormal.inner_right_fintype]
    have h₂ : ⟪v, wordHamiltonian K v⟫_ℂ = ∑ u, ∑ w,
        ⟪E w, wordHamiltonian K (E u)⟫_ℂ * (starRingEnd ℂ (a w) * a u) := by
      simp only [v, map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    rw [← h₁, ← h₂]
    exact hlam v

private theorem wordsExt {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : OrthonormalBasis ι ℂ H) {S T : H →L[ℂ] H}
    (h : ∀ w u, ⟪E w, S (E u)⟫_ℂ = ⟪E w, T (E u)⟫_ℂ) : S = T :=
  coe_injective (E.toBasis.ext fun u ↦ by
    simpa using InnerProductSpace.ext_inner_left_basis E.toBasis fun w ↦ by simpa using h w u)

/-- The clock Hamiltonian on words is self-adjoint. This is read off from the neutral ring.
Auxiliary to `module: ring-clock-family.heat`. -/
theorem isSelfAdjoint_wordHamiltonian (B' : C) [ExactPairing B B'] [IsStandard B B']
    (hb : IsUnitCopies b) (h : 2 ≤ n * R) (hK : IsSelfAdjoint K) :
    IsSelfAdjoint (wordHamiltonian K : Words n R V →L[ℂ] Words n R V) := by
  classical
  obtain ⟨E, hE⟩ := exists_orthonormalBasis_words n R V
  let : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have : IsStandard (𝟙_ (Center C)).1 (𝟙_ C) := isStandard_tensorUnit
  let H := clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' b h K
  have hH : IsSelfAdjoint H :=
    (clockHamiltonian_isSelfAdjoint_and_commute _ (isUnitary C).prop_unit _ B' hb h hK).1
  let t (u w : Fin (n * R) → Letter n R V) := ⟪E w, wordHamiltonian K (E u)⟫_ℂ
  let ket (u : Fin (n * R) → Letter n R V) : RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) :=
    𝟙 (𝟙_ C) ≫ unitWord b (n * R) u
  let r := traceForm (X := (𝟙_ (Center C)).1) (𝟙_ C) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C))
  have hr : r ≠ 0 := fun h₀ ↦ by
    have h₁ : 𝟙 (𝟙_ C) = 0 := traceForm_self_eq_zero_iff (X := (𝟙_ (Center C)).1) (𝟙_ C) |>.1 h₀
    simpa using congrArg unitScalar h₁
  have hket (w u) : ⟪ket w, ket u⟫_ℂ = if w = u then r else 0 :=
    traceForm_comp_unitWord (𝟙_ (Center C)) (𝟙_ C) hb (n * R) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) w u
  have hHket (u) : H (ket u) = ∑ w, t u w • ket w := by
    simp only [t, hE]
    exact clockHamiltonian_comp_unitWord _ (isUnitary C).prop_unit _ B B' hb h K (𝟙 (𝟙_ C)) u
  -- the matrix is hermitian
  have ht (u w) : t u w = starRingEnd ℂ (t w u) := by
    have h₁ : ⟪ket w, H (ket u)⟫_ℂ = t u w * r := by
      simp [hHket, inner_sum, inner_smul_right, hket]
    have h₂ : ⟪H (ket w), ket u⟫_ℂ = starRingEnd ℂ (t w u) * r := by
      simp [hHket, sum_inner, inner_smul_left, hket]
    refine mul_right_cancel₀ hr (h₁.symm.trans (Eq.trans ?_ h₂))
    rw [← adjoint_inner_left, hH.adjoint_eq]
  rw [isSelfAdjoint_iff']
  refine wordsExt E fun w u ↦ ?_
  rw [adjoint_inner_right, ← inner_conj_symm]
  exact (ht u w).symm

end CategoryTheory.Center
