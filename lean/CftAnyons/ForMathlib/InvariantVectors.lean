/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Operators on the invariant vectors of a group of unitaries

An isometry `j : K → H` identifies `K` with the vectors that are invariant under a group `G` of
unitaries of `H`. An operator that commutes with `G` restricts to `K`. For a finite group that
normalises a von Neumann algebra `M`, the compression to `K` of an element of `M` is the restriction
of its average over `G`, which lies in `M` and commutes with `G`.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace LinearIsometry

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}

/-- A member of the group fixes the invariant vectors. -/
theorem unitary_apply_of_range_eq (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ})
    {u : unitary (H →L[ℂ] H)} (hu : u ∈ G) (ξ : K) : (u : H →L[ℂ] H) (j ξ) = j ξ := by
  have h : j ξ ∈ range j := ⟨ξ, rfl⟩
  rw [hj] at h
  exact h u hu

/-- The adjoint of a member of the group fixes the invariant vectors. -/
theorem star_unitary_apply_of_range_eq (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ})
    {u : unitary (H →L[ℂ] H)} (hu : u ∈ G) (ξ : K) : star (u : H →L[ℂ] H) (j ξ) = j ξ := by
  have h := unitary_apply_of_range_eq hj (inv_mem hu) ξ
  rwa [show ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = star (u : H →L[ℂ] H) from
    Unitary.coe_star] at h

variable [CompleteSpace K]

/-- The adjoint of an isometry is a left inverse. -/
theorem adjoint_apply_apply (j : K →ₗᵢ[ℂ] H) (ξ : K) :
    adjoint j.toContinuousLinearMap (j ξ) = ξ := by
  refine ext_inner_left ℂ fun η ↦ ?_
  rw [adjoint_inner_right]
  exact j.inner_map_map η ξ

/-- An operator that commutes with the group restricts to the invariant vectors: its restriction is
the compression. -/
theorem apply_adjoint_apply_of_commute
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) {a : H →L[ℂ] H}
    (ha : ∀ u ∈ G, Commute a (u : H →L[ℂ] H)) (ξ : K) :
    j (adjoint j.toContinuousLinearMap (a (j ξ))) = a (j ξ) := by
  obtain ⟨η, hη⟩ : a (j ξ) ∈ range j := by
    rw [hj]
    intro u hu
    rw [← mul_apply_eq_comp, ← (ha u hu).eq, mul_apply_eq_comp, unitary_apply_of_range_eq hj hu]
  rw [← hη, adjoint_apply_apply]

/-- The adjoint of an operator that commutes with the group commutes with the group. -/
theorem _root_.Commute.star_left_of_forall_mem {a : H →L[ℂ] H}
    (ha : ∀ u ∈ G, Commute a (u : H →L[ℂ] H)) :
    ∀ u ∈ G, Commute (star a) (u : H →L[ℂ] H) := fun u hu ↦ by
  have h := (ha u⁻¹ (inv_mem hu)).star_star
  rwa [show ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = star (u : H →L[ℂ] H) from
    Unitary.coe_star, star_star] at h

/-- If `S` is the restriction of `a`, which commutes with the group, then the adjoint of `S` is the
restriction of the adjoint of `a`. -/
theorem apply_star_eq_of_commute (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ})
    {a : H →L[ℂ] H} (ha : ∀ u ∈ G, Commute a (u : H →L[ℂ] H)) {S : K →L[ℂ] K}
    (hS : ∀ ξ, j (S ξ) = a (j ξ)) (ξ : K) : j (star S ξ) = star a (j ξ) := by
  rw [← apply_adjoint_apply_of_commute hj (Commute.star_left_of_forall_mem ha)]
  congr 1
  refine ext_inner_left ℂ fun ζ ↦ ?_
  rw [star_eq_adjoint, star_eq_adjoint, adjoint_inner_right, adjoint_inner_right,
    ← j.inner_map_map, hS, ← adjoint_inner_right]
  rfl

/-- A unitary operator that commutes with the group restricts to a unitary operator on the invariant
vectors. -/
theorem exists_unitary_apply_eq (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ})
    (w : unitary (H →L[ℂ] H)) (hw : ∀ u ∈ G, Commute (w : H →L[ℂ] H) (u : H →L[ℂ] H)) :
    ∃ v : unitary (K →L[ℂ] K), ∀ ξ, j ((v : K →L[ℂ] K) ξ) = (w : H →L[ℂ] H) (j ξ) := by
  let S := adjoint j.toContinuousLinearMap ∘L (w : H →L[ℂ] H) ∘L j.toContinuousLinearMap
  have hS (ξ : K) : j (S ξ) = (w : H →L[ℂ] H) (j ξ) := apply_adjoint_apply_of_commute hj hw ξ
  have hS' (ξ : K) : j (star S ξ) = star (w : H →L[ℂ] H) (j ξ) :=
    apply_star_eq_of_commute hj hw hS ξ
  have h1 : star (w : H →L[ℂ] H) * w = 1 := Unitary.coe_star_mul_self w
  have h2 : (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self w
  refine ⟨⟨S, Unitary.mem_iff.2 ⟨?_, ?_⟩⟩, hS⟩ <;> ext ξ <;> refine j.injective ?_
  · rw [mul_apply_eq_comp, hS', hS, ← mul_apply_eq_comp, h1]
    rfl
  · rw [mul_apply_eq_comp, hS, hS', ← mul_apply_eq_comp, h2]
    rfl

/-- For `x` in a von Neumann algebra that a finite group of unitaries normalises, the compression of
`x` to the invariant vectors is the restriction of an element of the algebra that commutes with the
group, namely of the average of `x`. -/
theorem exists_mem_commute_apply_adjoint_apply {M : VonNeumannAlgebra H} [Finite G]
    (hG : ∀ u ∈ G, ∀ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ M)
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∃ e ∈ M, (∀ u ∈ G, Commute e (u : H →L[ℂ] H)) ∧
      ∀ ξ, j (adjoint j.toContinuousLinearMap (x (j ξ))) = e (j ξ) := by
  have := Fintype.ofFinite G
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set s : H →L[ℂ] H := ∑ u : G, (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H) with hs
  have hsG : ∀ u ∈ G, (u : H →L[ℂ] H) * s = s * u := by
    intro u hu
    have h1 : star (u : H →L[ℂ] H) * u = 1 := Unitary.coe_star_mul_self u
    rw [hs, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨u, hu⟩ : G)) _ _ fun v ↦ ?_
    simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, Submonoid.coe_mul, star_mul]
    rw [mul_assoc _ (star (v : H →L[ℂ] H) * star (u : H →L[ℂ] H)) (u : H →L[ℂ] H),
      mul_assoc (star (v : H →L[ℂ] H)), h1, mul_one]
    simp only [mul_assoc]
  have he : ∀ u ∈ G, Commute ((Fintype.card G : ℂ)⁻¹ • s) (u : H →L[ℂ] H) := fun u hu ↦ by
    rw [commute_iff_eq, smul_mul_assoc, mul_smul_comm, hsG u hu]
  refine ⟨(Fintype.card G : ℂ)⁻¹ • s, M.toStarSubalgebra.smul_mem
    (sum_mem fun u _ ↦ hG u.1 u.2 x hx) _, he, fun ξ ↦ ?_⟩
  rw [← apply_adjoint_apply_of_commute hj he]
  congr 1
  refine ext_inner_left ℂ fun ζ ↦ ?_
  rw [adjoint_inner_right, adjoint_inner_right, smul_apply, inner_smul_right, hs, sum_apply,
    inner_sum]
  have hterm (u : G) : ⟪j ζ, ((u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) (j ξ)⟫_ℂ =
      ⟪j ζ, x (j ξ)⟫_ℂ := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, star_unitary_apply_of_range_eq hj u.2,
      ← adjoint_inner_left, ← star_eq_adjoint, star_unitary_apply_of_range_eq hj u.2]
  refine Eq.trans ?_ (congrArg _ (Finset.sum_congr rfl fun u _ ↦ (hterm u).symm))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]
  rfl

end LinearIsometry
