/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DiffeomorphismCovariantNet

/-!
# The net of fixed points of a group of symmetries

A group `G` of unitaries is a symmetry group of a local Möbius-covariant net if it fixes the vacuum,
preserves the arc algebras and commutes with the Möbius representation. The net of fixed points
acts on the vectors that are invariant under `G`; its arc algebras are the restrictions of the
operators that commute with `G`. Diffeomorphism covariance compatible with `G` asks for
implementers that commute with `G` up to phases.
-/

@[expose] public section

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The group `G` of unitaries is a symmetry group of the net `A`: its members fix the vacuum, map
every arc algebra into itself and commute with the Möbius representation. Since `G` is a group,
they map every arc algebra onto itself. `db: net-symmetry-group` -/
structure LocalMobiusNet.IsSymmetryGroup (A : LocalMobiusNet H)
    (G : Subgroup (unitary (H →L[ℂ] H))) : Prop where
  /-- The vacuum is invariant. -/
  vacuum : ∀ u ∈ G, (u : H →L[ℂ] H) A.vacuum = A.vacuum
  /-- Conjugation by a member of `G` maps every arc algebra into itself. -/
  conj_mem : ∀ u ∈ G, ∀ I : ProperArc, ∀ a ∈ A.algebras I,
    (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ A.algebras I
  /-- The members of `G` commute with the Möbius representation. -/
  commute : ∀ u ∈ G, ∀ m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ,
    Commute (u : H →L[ℂ] H) (A.U m : H →L[ℂ] H)

/-- `B` is the net of fixed points of `G` in `A`, on a space `K` that the isometry `j` identifies
with the vectors invariant under `G`: the algebra of an arc consists of the restrictions to `K` of
the operators of the arc algebra of `A` that commute with `G`. Given `A`, `G` and `j`, there is at
most one such net. `db: fixed-point-net` -/
structure IsFixedPointNet (A : LocalMobiusNet H) (G : Subgroup (unitary (H →L[ℂ] H)))
    (j : K →ₗᵢ[ℂ] H) (B : LocalMobiusNet K) : Prop where
  /-- The range of `j` is the space of the invariant vectors. -/
  range : Set.range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}
  /-- The arc algebras are the restrictions of the operators that commute with `G`. -/
  mem_algebras : ∀ (I : ProperArc) (T : K →L[ℂ] K), T ∈ B.algebras I ↔
    ∃ a ∈ A.algebras I, (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = a (j ξ)
  /-- The Möbius representation is the restriction. -/
  map_U : ∀ (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) (ξ : K),
    j ((B.U m : K →L[ℂ] K) ξ) = (A.U m : H →L[ℂ] H) (j ξ)
  /-- The vacuum is the same vector. -/
  map_vacuum : j B.vacuum = A.vacuum

/-- The net is diffeomorphism covariant (`IsDiffeomorphismCovariant`) with implementers that commute
with every member of `G` up to a phase. For the trivial group this is diffeomorphism covariance.
`db: equivariant-diffeomorphism-covariance` -/
def LocalMobiusNet.IsDiffeomorphismCovariantWith (A : LocalMobiusNet H)
    (G : Subgroup (unitary (H →L[ℂ] H))) : Prop :=
  ∃ U : circleDiffeoGroup → unitary (H →L[ℂ] H),
    LocalImplementers A.toCircleNet circleDiffeoGroup U ∧ IsProjectivelyContinuous U ∧
    (∀ (g : circleDiffeoGroup) (I : ProperArc), (∀ p ∈ (I : Set (OnePoint ℝ)), g.val p = p) →
      (U g : H →L[ℂ] H) ∈ (A.algebras I).commutant) ∧
    (∀ m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ, ∃ g : circleDiffeoGroup,
      (∀ p, g.val p = m • p) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (U g : H →L[ℂ] H) = z • (A.U m : H →L[ℂ] H)) ∧
    ∀ u ∈ G, ∀ g, ∃ z : ℂ, ‖z‖ = 1 ∧
      (u : H →L[ℂ] H) * (U g : H →L[ℂ] H) = z • ((U g : H →L[ℂ] H) * (u : H →L[ℂ] H))

/-- For the trivial group, compatible diffeomorphism covariance is diffeomorphism covariance.
`db: equivariant-diffeomorphism-covariance` -/
theorem LocalMobiusNet.isDiffeomorphismCovariantWith_bot {A : LocalMobiusNet H} :
    A.IsDiffeomorphismCovariantWith ⊥ ↔ A.IsDiffeomorphismCovariant := by
  refine exists_congr fun U ↦ ⟨fun ⟨h₁, h₂, h₃, h₄, _⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦
    ⟨h₁, h₂, h₃, h₄, fun u hu g ↦ ⟨1, by simp, ?_⟩⟩⟩
  rw [Subgroup.mem_bot.1 hu]
  simp

/-- The trivial group is a symmetry group of every net. `db: net-symmetry-group` -/
theorem LocalMobiusNet.isSymmetryGroup_bot (A : LocalMobiusNet H) : A.IsSymmetryGroup ⊥ where
  vacuum u hu := by simp [Subgroup.mem_bot.1 hu]
  conj_mem u hu I a ha := by simpa [Subgroup.mem_bot.1 hu] using ha
  commute u hu m := by simp [Subgroup.mem_bot.1 hu]

/-- Every net is the net of fixed points of the trivial group. `db: fixed-point-net` -/
theorem isFixedPointNet_bot (A : LocalMobiusNet H) :
    IsFixedPointNet A ⊥ LinearIsometry.id A where
  range := by ext ξ; simp [Subgroup.mem_bot]
  mem_algebras I T := by
    refine ⟨fun h ↦ ⟨T, h, fun u hu ↦ by simp [Subgroup.mem_bot.1 hu], fun ξ ↦ rfl⟩, ?_⟩
    rintro ⟨a, ha, -, h⟩
    rwa [show T = a from ContinuousLinearMap.ext h]
  map_U m ξ := rfl
  map_vacuum := rfl

end CftAnyons
