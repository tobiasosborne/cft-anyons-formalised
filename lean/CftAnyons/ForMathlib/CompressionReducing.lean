/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CompressionClosed
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # The algebra of operators with a lift that reduces the range of an isometry -/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace Pointwise

variable {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For an isometry `J` the operators `Z` that commute with `J J†` and compress to `B` are those
with `Z J = J B` and `Z† J = J B†`. Auxiliary to `module: joint-compression-rules.contains`. -/
theorem LinearIsometry.commute_range_and_compression_eq_iff (J : K →ₗᵢ[ℂ] G) {Z : G →L[ℂ] G}
    {B : K →L[ℂ] K} :
    (Commute (J.toContinuousLinearMap ∘L J.toContinuousLinearMap†) Z ∧
      J.toContinuousLinearMap† ∘L Z ∘L J.toContinuousLinearMap = B) ↔
    Z ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L B ∧
      Z† ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L B† := by
  set V := J.toContinuousLinearMap
  have hV : V† ∘L V = .id ℂ K := J.adjoint_comp_self
  have key {Z : G →L[ℂ] G} (h : Commute (V ∘L V†) Z) : Z ∘L V = V ∘L V† ∘L Z ∘L V := by
    calc
      Z ∘L V = (Z ∘L (V ∘L V†)) ∘L V := by
        simp only [ContinuousLinearMap.comp_assoc, hV, ContinuousLinearMap.comp_id]
      _ = ((V ∘L V†) ∘L Z) ∘L V := congrArg (· ∘L V) h.eq.symm
      _ = V ∘L V† ∘L Z ∘L V := by simp only [ContinuousLinearMap.comp_assoc]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨key h, ?_⟩
    have hs : Commute (V ∘L V†) (Z†) := by
      simpa only [star_eq_adjoint, adjoint_comp, adjoint_adjoint] using h.star_star
    simpa only [adjoint_comp, adjoint_adjoint, ContinuousLinearMap.comp_assoc] using key hs
  · rintro ⟨h, hs⟩
    have hs' : V† ∘L Z = B ∘L V† := by
      simpa only [adjoint_comp, adjoint_adjoint] using congrArg adjoint hs
    constructor
    · change (V ∘L V†) ∘L Z = Z ∘L (V ∘L V†)
      rw [ContinuousLinearMap.comp_assoc, hs', ← ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc, h]
    · rw [h, ← ContinuousLinearMap.comp_assoc, hV, ContinuousLinearMap.id_comp]

/-- The operators `B` with a lift `Z` in a von Neumann algebra, `Z J = J B` and `Z† J = J B†` for an
isometry `J`, form a von Neumann algebra.
Auxiliary to `module: joint-compression-rules.contains`. -/
theorem VonNeumannAlgebra.exists_mem_iff_exists_lift (M : VonNeumannAlgebra G) (J : K →ₗᵢ[ℂ] G) :
    ∃ N : VonNeumannAlgebra K, ∀ B, B ∈ N ↔
      ∃ Z ∈ M, Z ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L B ∧
        Z† ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L B† := by
  let P := J.toContinuousLinearMap ∘L J.toContinuousLinearMap†
  let T := (M.commutant : Set (G →L[ℂ] G)) ∪ {P}
  have hT : ∀ X ∈ T, star X ∈ T := by
    rintro X (hX | rfl)
    · exact Or.inl (star_mem hX)
    · exact Or.inr (by simp [P, star_eq_adjoint, adjoint_comp])
  have hcomm : T.centralizer = (M : Set (G →L[ℂ] G)) ∩ Set.centralizer {P} := by
    rw [Set.centralizer_union, VonNeumannAlgebra.coe_commutant, M.centralizer_centralizer]
  have hclosed := CftAnyons.centralizer_centralizer_image_compression T hT J (Or.inr rfl)
  rw [hcomm] at hclosed
  set S := (fun X ↦ J.toContinuousLinearMap† ∘L X ∘L J.toContinuousLinearMap) ''
    ((M : Set (G →L[ℂ] G)) ∩ Set.centralizer {P})
  have hS (B : K →L[ℂ] K) : B ∈ S ↔
      ∃ Z ∈ M, Z ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L B ∧
        Z† ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L B† := by
    simp only [← J.commute_range_and_compression_eq_iff]
    refine exists_congr fun Z ↦ ?_
    rw [Set.mem_inter_iff, Set.mem_centralizer_iff, Set.forall_mem_singleton, and_assoc]
    rfl
  have hstar : star S ⊆ S := fun B hB ↦ by
    obtain ⟨Z, hZ, h, h'⟩ := (hS _).1 (Set.mem_star.1 hB)
    refine (hS B).2 ⟨star Z, star_mem hZ, ?_, ?_⟩
    · simpa only [star_eq_adjoint, adjoint_adjoint] using h'
    · simpa only [star_eq_adjoint, adjoint_adjoint] using h
  let D := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (K →L[ℂ] K))
  have hD : (D : Set (K →L[ℂ] K)) = S := by
    rw [StarSubalgebra.coe_centralizer_centralizer, Set.union_eq_left.2 hstar, hclosed]
  refine ⟨⟨D, ?_⟩, fun B ↦ (Set.ext_iff.1 hD B).trans (hS B)⟩
  change (D : Set (K →L[ℂ] K)).centralizer.centralizer = D
  rw [hD, hclosed]
