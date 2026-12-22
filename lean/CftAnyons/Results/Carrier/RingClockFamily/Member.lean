/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Results.Carrier.RingClockFamily.Lower
public import CftAnyons.Results.Fusion.NestedBlockBend
public import CftAnyons.Results.Fusion.RingOfBlocks

/-!
# The clock Hamiltonian as a natural family

The clock Hamiltonians of the rings of `N` blocks `Y^m` at all punctures are the diagonal blocks of
one self-adjoint element of the natural family algebra of the ring of `N m` cells `Y`.
-/

@[expose] public section

universe v u

open CftAnyons CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing ContinuousLinearMap

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Two unit copies do not fit into the unit object. -/
private theorem pos_of_isUnitCopies {Y : C} {m n R : ℕ} {V : Type*}
    {b : Letter n R V → (𝟙_ C ⟶ tensorPow Y m)} (hb : IsUnitCopies b) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  swap
  · exact hm
  exfalso
  let l : Letter n R V := idleLetter True none
  let l' : Letter n R V := idleLetter False none
  have hl : l ≠ l' := fun h ↦ by
    have h₁ := congrArg (fun a ↦ a.1) h
    simp [l, l', idleLetter] at h₁
  let c (a : Letter n R V) : 𝟙_ C ⟶ 𝟙_ C := b a
  have h₁ (a) : c a ≫ (c a)† = 𝟙 _ := hb.1 a
  have h₂ : c l ≫ (c l')† = 0 := hb.2 l l' hl
  have hc (a) : c a = unitScalar (c a) • 𝟙 (𝟙_ C) := (unitScalar_smul_id _).symm
  have h₀ (a) : unitScalar (c a) ≠ 0 := fun h ↦ by
    have h₃ := h₁ a
    rw [hc a, h, zero_smul, Limits.zero_comp] at h₃
    simpa using congrArg unitScalar h₃
  rw [hc l, hc l'] at h₂
  have h₃ := congrArg unitScalar h₂
  simp [h₀] at h₃

/-- The diagonal blocks of a sum. -/
private theorem block_sum {Y : C} {M : ℕ} {ι : Type*} (s : Finset ι)
    (S : ι → naturalFamilyAlgebra C Y M) (p : Puncture C) :
    block ((∑ j ∈ s, S j : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p =
      ∑ j ∈ s, block (S j : PunctureSum C Y M →L[ℂ] _) p p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact block_zero p p
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    exact block_add _ _ p p

/-- An operator with these diagonal blocks, not yet self-adjoint. -/
private theorem exists_family (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n R : ℕ}
    {V : Type*} [Fintype V] [DecidableEq V] {b : Letter n R V → (𝟙_ C ⟶ tensorPow Y m)}
    (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    letI := tensorPowExactPairing Y Y' m
    ∃ S : naturalFamilyAlgebra C Y (n * R * m), ∀ (p : Puncture C)
      (f : RingSpace p.obj.obj p.dual (tensorPow Y m) (n * R)),
      block (S : PunctureSum C Y (n * R * m) →L[ℂ] _) p p (f ≫ (blockPowerIso Y m (n * R)).hom) =
        (clockHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) b h K f ≫
          (blockPowerIso Y m (n * R)).hom : RingSpace p.obj.obj p.dual Y (n * R * m)) := by
  let := tensorPowExactPairing Y Y' m
  have : NeZero (n * R * m) := ⟨(Nat.mul_pos (by omega) (pos_of_isUnitCopies hb)).ne'⟩
  have key {a l : ℕ} (hal : a + l = n * R) (j : ℤ)
      (T : tensorPow (tensorPow Y m) a ⟶ tensorPow (tensorPow Y m) a) :=
    exists_mem_arcSubalgebra_blockArc Y Y' hal (by rw [← add_mul, hal]) j T
  choose S₁ _ h₁ using fun j : Fin (n * R) ↦
    key (show 1 + (n * R - 1) = n * R by omega) j (clockSiteTerm b K j)
  choose S₂ _ h₂ using fun j : Fin (n * R) ↦
    key (show 2 + (n * R - 2) = n * R by omega) j (clockBondTerm b)
  refine ⟨∑ j, (S₁ j + S₂ j), fun p f ↦ ?_⟩
  let g : RingSpace p.obj.obj p.dual (tensorPow Y m) (n * R) →ₗ[ℂ]
      RingSpace p.obj.obj p.dual Y (n * R * m) :=
    Linear.rightComp ℂ p.obj.obj.1 (blockPowerIso Y m (n * R)).hom
  rw [block_sum]
  refine (sum_apply _ _ _).trans (Eq.trans ?_ (congrArg g
    (sum_apply _ _ (f : RingSpace p.obj.obj p.dual (tensorPow Y m) (n * R)))).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (congrArg₂ (· + ·) (h₁ j p f) (h₂ j p f)).trans (map_add g _ _).symm

/-- The clock Hamiltonians of the rings of `N` blocks `Y^m` at all punctures are the diagonal blocks
of one self-adjoint natural family on the ring of `N m` cells `Y`.
`module: ring-clock-family.member` -/
theorem exists_clockHamiltonian_family {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (Y Y' : C)
    [ExactPairing Y Y'] [IsStandard Y Y'] {m n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {b : Letter n R V → (𝟙_ C ⟶ tensorPow Y m)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    {K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)}
    (hK : IsSelfAdjoint K) :
    letI := tensorPowExactPairing Y Y' m
    ∃ S : naturalFamilyAlgebra C Y (n * R * m), IsSelfAdjoint S ∧ ∀ (p : Puncture C)
      (f : RingSpace p.obj.obj p.dual (tensorPow Y m) (n * R)),
      block (S : PunctureSum C Y (n * R * m) →L[ℂ] _) p p (f ≫ (blockPowerIso Y m (n * R)).hom) =
        (clockHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) b h K f ≫
          (blockPowerIso Y m (n * R)).hom : RingSpace p.obj.obj p.dual Y (n * R * m)) := by
  let := tensorPowExactPairing Y Y' m
  have : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  obtain ⟨S, hS⟩ := exists_family Y Y' hb h K
  have hadj (p : Puncture C) : (block (S : PunctureSum C Y (n * R * m) →L[ℂ] _) p p).adjoint =
      block (S : PunctureSum C Y (n * R * m) →L[ℂ] _) p p := by
    obtain ⟨W, hW⟩ := exists_blockPower_linearIsometryEquiv p.obj.obj p.dual Y m (n * R)
    let H := clockHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) b h K
    have hH : IsSelfAdjoint H := (clockHamiltonian_isSelfAdjoint_and_commute p.obj.obj
      p.obj.property p.dual (dualPow Y' m) hb h hK).1
    have hSW (f) : block (S : PunctureSum C Y (n * R * m) →L[ℂ] _) p p (W f) = W (H f) := by
      exact (congrArg _ (hW f)).trans ((hS p f).trans (hW (H f)).symm)
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    obtain ⟨f, rfl⟩ := W.surjective x
    obtain ⟨g, rfl⟩ := W.surjective y
    rw [adjoint_inner_right, hSW, hSW, W.inner_map_map, W.inner_map_map, ← adjoint_inner_right,
      hH.adjoint_eq]
  refine ⟨(1 / 2 : ℂ) • (S + star S), ?_, fun p f ↦ ?_⟩
  · refine IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) ?_
    exact IsSelfAdjoint.add_star_self S
  · refine Eq.trans ?_ (hS p f)
    have h₁ : block (((1 / 2 : ℂ) • (S + star S) : naturalFamilyAlgebra C Y (n * R * m)) :
        PunctureSum C Y (n * R * m) →L[ℂ] _) p p =
          block (S : PunctureSum C Y (n * R * m) →L[ℂ] _) p p := by
      change (1 / 2 : ℂ) • (block (S : PunctureSum C Y (n * R * m) →L[ℂ] _) p p +
        block (star (S : PunctureSum C Y (n * R * m) →L[ℂ] _)) p p) = _
      rw [block_star, hadj, ← two_smul ℂ, smul_smul]
      norm_num
    rw [h₁]

end CategoryTheory.Center
