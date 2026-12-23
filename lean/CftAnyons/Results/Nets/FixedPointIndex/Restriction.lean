/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex
import CftAnyons.Results.Nets.FixedPointCommutant

/-!
# Restriction to the vectors fixed by a finite group

Let `G` be a finite group of unitaries on `H` and `j : K → H` an isometry onto the vectors fixed by
`G`. An operator `a` that commutes with `G` restricts to the operator `j† a j` of `K`. If `G`
normalises a von Neumann algebra `P` and a fixed vector is cyclic for the commutant of `P`, then the
restrictions of the fixed points of `P` form a von Neumann algebra on `K`.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped Pointwise

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}

/-! ### Conjugation by the group -/

/-- If conjugation by `G` preserves a set of operators, it preserves its commutant.
A step in the proof of `module: fixed-point-index.main`. -/
theorem conj_mem_centralizer {S : Set (H →L[ℂ] H)}
    (hS : ∀ u ∈ G, ∀ a ∈ S, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ S) :
    ∀ u ∈ G, ∀ c ∈ S.centralizer,
      (u : H →L[ℂ] H) * c * star (u : H →L[ℂ] H) ∈ S.centralizer := by
  intro u hu c hc a ha
  have h₁ : star (u : H →L[ℂ] H) * u = 1 := Unitary.coe_star_mul_self u
  have h₂ : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self u
  have h := hc _ (hS u⁻¹ (inv_mem hu) a ha)
  rw [show ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = star (u : H →L[ℂ] H) from
    Unitary.coe_star, star_star] at h
  calc a * (u * c * star (u : H →L[ℂ] H))
      = u * (star (u : H →L[ℂ] H) * a * u * c) * star (u : H →L[ℂ] H) := by
        simp only [← mul_assoc, h₂, one_mul]
    _ = u * (c * (star (u : H →L[ℂ] H) * a * u)) * star (u : H →L[ℂ] H) := by rw [h]
    _ = u * c * star (u : H →L[ℂ] H) * a := by simp only [mul_assoc, h₂, mul_one]

/-- The adjoint of an operator that commutes with `G` commutes with `G`.
A step in the proof of `module: fixed-point-index.main`. -/
theorem commute_star_of_forall_commute {a : H →L[ℂ] H}
    (ha : ∀ u ∈ G, Commute a (u : H →L[ℂ] H)) :
    ∀ u ∈ G, Commute (star a) (u : H →L[ℂ] H) := fun u hu ↦ by
  have h := (ha u⁻¹ (inv_mem hu)).star_star
  rwa [show ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = star (u : H →L[ℂ] H) from
    Unitary.coe_star, star_star] at h

/-! ### Restriction -/

/-- The isometry `j` as a bounded operator has `j† j = 1`. -/
private theorem adjoint_comp_self (j : K →ₗᵢ[ℂ] H) (ξ : K) :
    adjoint j.toContinuousLinearMap (j ξ) = ξ :=
  DFunLike.congr_fun (j.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp j.norm_map) ξ

/-- The restriction of `a` is the compression `j† a j`.
A step in the proof of `module: fixed-point-index.main`. -/
theorem eq_compress_of_intertwines {a : H →L[ℂ] H} {T : K →L[ℂ] K} (h : ∀ ξ, j (T ξ) = a (j ξ)) :
    T = adjoint j.toContinuousLinearMap ∘L a ∘L j.toContinuousLinearMap := by
  ext ξ
  change T ξ = adjoint j.toContinuousLinearMap (a (j ξ))
  rw [← h, adjoint_comp_self]

/-- An operator that commutes with `G` preserves the range of `j`: `j (j† a j) = a j`.
A step in the proof of `module: fixed-point-index.main`. -/
theorem intertwines_compress (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ})
    {a : H →L[ℂ] H} (ha : ∀ u ∈ G, Commute a (u : H →L[ℂ] H)) (ξ : K) :
    j ((adjoint j.toContinuousLinearMap ∘L a ∘L j.toContinuousLinearMap) ξ) = a (j ξ) := by
  have hfix : j ξ ∈ {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ} := hj ▸ mem_range_self ξ
  obtain ⟨η, hη⟩ : a (j ξ) ∈ range j := by
    rw [hj]
    intro u hu
    rw [← mul_apply_eq_comp, ← (ha u hu).eq, mul_apply_eq_comp, hfix u hu]
  change j (adjoint j.toContinuousLinearMap (a (j ξ))) = a (j ξ)
  rw [← hη, adjoint_comp_self]

/-- The restriction `T` of an operator `a` that commutes with `G` satisfies `j† a = T j†`.
A step in the proof of `module: fixed-point-index.main`. -/
theorem adjoint_comp_eq (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ})
    {a : H →L[ℂ] H} (ha : ∀ u ∈ G, Commute a (u : H →L[ℂ] H)) {T : K →L[ℂ] K}
    (h : ∀ ξ, j (T ξ) = a (j ξ)) :
    adjoint j.toContinuousLinearMap ∘L a = T ∘L adjoint j.toContinuousLinearMap := by
  have h' : star a ∘L j.toContinuousLinearMap = j.toContinuousLinearMap ∘L star T := by
    rw [eq_compress_of_intertwines h]
    ext ξ
    have := intertwines_compress hj (commute_star_of_forall_commute ha) ξ
    simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc] at this ⊢
    exact this.symm
  have := congrArg adjoint h'
  simpa only [star_eq_adjoint, adjoint_comp, adjoint_adjoint] using this

/-- The restriction of the adjoint is the adjoint of the restriction.
A step in the proof of `module: fixed-point-index.main`. -/
theorem intertwines_star (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ})
    {a : H →L[ℂ] H} (ha : ∀ u ∈ G, Commute a (u : H →L[ℂ] H)) {T : K →L[ℂ] K}
    (h : ∀ ξ, j (T ξ) = a (j ξ)) (ξ : K) : j (star T ξ) = star a (j ξ) := by
  have := congrArg adjoint (adjoint_comp_eq hj ha h)
  simp only [adjoint_comp, adjoint_adjoint] at this
  exact (DFunLike.congr_fun this ξ).symm

/-- If `G` normalises the von Neumann algebra `P` and fixes a vector that is cyclic for the
commutant of `P`, then the restrictions of the members of `P` that commute with `G` form a von
Neumann algebra. A step in the proof of `module: fixed-point-index.main`. -/
theorem exists_vonNeumannAlgebra_restrict {P : VonNeumannAlgebra H} {Ω : H}
    (hΩ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (P.commutant : Set (H →L[ℂ] H)))) [Finite G]
    (hG : ∀ u ∈ G, ∀ a ∈ P, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ P)
    (hGΩ : ∀ u ∈ G, (u : H →L[ℂ] H) Ω = Ω)
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) :
    ∃ Q : VonNeumannAlgebra K, ∀ T, T ∈ Q ↔
      ∃ a ∈ P, (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = a (j ξ) := by
  let s : Set (K →L[ℂ] K) := {S | ∃ c ∈ P.commutant, (∀ u ∈ G, Commute c (u : H →L[ℂ] H)) ∧
    ∀ ξ, j (S ξ) = c (j ξ)}
  have hs : star s ⊆ s := fun S ⟨c, hc, hcG, h⟩ ↦
    ⟨star c, star_mem hc, commute_star_of_forall_commute hcG, fun ξ ↦ by
      simpa using intertwines_star hj hcG h ξ⟩
  let Q : VonNeumannAlgebra K :=
    { toStarSubalgebra := StarSubalgebra.centralizer ℂ s
      centralizer_centralizer' := by
        simp [StarSubalgebra.coe_centralizer, centralizer_centralizer_centralizer] }
  refine ⟨Q, fun T ↦ ?_⟩
  have hc : ∀ u ∈ G, ∀ a ∈ P.commutant, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ P.commutant :=
    fun u hu a ha ↦ by
      rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant] at ha ⊢
      exact conj_mem_centralizer hG u hu a ha
  have h := commute_fixedPoints_iff hΩ G hc hGΩ j hj T
  rw [P.commutant_commutant] at h
  rw [← h]
  change T ∈ (StarSubalgebra.centralizer ℂ s : Set (K →L[ℂ] K)) ↔ _
  rw [StarSubalgebra.coe_centralizer,
    union_eq_self_of_subset_right hs, mem_centralizer_iff]
  exact ⟨fun h S c hc hcG hS ↦ h S ⟨c, hc, hcG, hS⟩, fun h S ⟨c, hc, hcG, hS⟩ ↦ h S c hc hcG hS⟩

/-- The sum of the conjugates of an operator over `G` commutes with `G`.
A step in the proof of `module: fixed-point-index.main`. -/
theorem commute_sum_conj [Fintype G] (a : H →L[ℂ] H) : ∀ u ∈ G,
    Commute (∑ v : G, (v.1 : H →L[ℂ] H) * a * star (v.1 : H →L[ℂ] H)) (u : H →L[ℂ] H) := by
  intro u hu
  have h₁ : star (u : H →L[ℂ] H) * u = 1 := Unitary.coe_star_mul_self u
  rw [commute_iff_eq, Finset.sum_mul, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft (⟨u, hu⟩ : G)) _ _ fun v ↦ ?_).symm
  change (u : H →L[ℂ] H) * (v.1 * a * star (v.1 : H →L[ℂ] H)) =
    ((u : H →L[ℂ] H) * v.1) * a * star ((u : H →L[ℂ] H) * v.1) * u
  rw [star_mul]
  simp only [mul_assoc, h₁, mul_one]

/-- Conjugation by a member of `G` does not change the compression to the fixed vectors.
A step in the proof of `module: fixed-point-index.main`. -/
theorem compress_conj (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) (a : H →L[ℂ] H)
    {u : unitary (H →L[ℂ] H)} (hu : u ∈ G) :
    adjoint j.toContinuousLinearMap ∘L ((u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H)) ∘L
      j.toContinuousLinearMap =
        adjoint j.toContinuousLinearMap ∘L a ∘L j.toContinuousLinearMap := by
  have h : star (u : H →L[ℂ] H) ∘L j.toContinuousLinearMap = j.toContinuousLinearMap := by
    ext ξ
    have hfix : j ξ ∈ {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ} := hj ▸ mem_range_self ξ
    have := hfix u⁻¹ (inv_mem hu)
    rwa [show ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = star (u : H →L[ℂ] H) from
      Unitary.coe_star] at this
  have h' : adjoint j.toContinuousLinearMap ∘L (u : H →L[ℂ] H) =
      adjoint j.toContinuousLinearMap := by
    simpa only [star_eq_adjoint, adjoint_comp, adjoint_adjoint] using congrArg adjoint h
  calc _ = (adjoint j.toContinuousLinearMap ∘L (u : H →L[ℂ] H)) ∘L a ∘L
        (star (u : H →L[ℂ] H) ∘L j.toContinuousLinearMap) := rfl
    _ = _ := by rw [h, h']

end CftAnyons
