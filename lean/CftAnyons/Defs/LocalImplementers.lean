/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleDiffeo
public import CftAnyons.Defs.CircleNet

/-! # Projective local implementers of diffeomorphisms on a net on the circle -/

@[expose] public section

open Set
open scoped ContDiff

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unitaries that implement the homeomorphisms of a group `G` on a net covariantly, locally and
multiplicatively up to a phase. It is used with `G = circleDiffeoGroup`.
`db: circle-net-local-implementers` -/
structure LocalImplementers (A : CircleNet H)
    (G : Subgroup (OnePoint ℝ ≃ₜ OnePoint ℝ)) (U : G → unitary (H →L[ℂ] H)) : Prop where
  /-- (D1) Conjugation by `U g` takes the algebra of an arc onto the algebra of its image. -/
  covariant : ∀ (g : G) (I : ProperArc),
    (fun a : H →L[ℂ] H ↦ (U g : H →L[ℂ] H) * a * star (U g : H →L[ℂ] H)) ''
      (A.algebras I : Set (H →L[ℂ] H)) =
        (A.algebras (I.map g.val) : Set (H →L[ℂ] H))
  /-- (D2) If the closure of the set of moved points lies in an arc, its algebra contains `U g`. -/
  local_mem : ∀ (g : G) (I : ProperArc),
    closure {p | g.val p ≠ p} ⊆ (I : Set (OnePoint ℝ)) →
      (U g : H →L[ℂ] H) ∈ A.algebras I
  /-- (D3) Products are respected up to a phase that may depend on the pair. -/
  projective_mul : ∀ g h : G, ∃ z : ℂ, ‖z‖ = 1 ∧
    (U g : H →L[ℂ] H) * (U h : H →L[ℂ] H) = z • (U (g * h) : H →L[ℂ] H)

/-- (D0) Continuity up to phases along smooth finite-dimensional families: if the diffeomorphisms
`h s`, `s ∈ S`, have lifts `F s` that are jointly smooth at every point of `S × ℝ`, then
`‖⟪η, U (h s) ξ⟫‖` is continuous in `s`. `db: circle-net-projective-continuity` -/
def IsProjectivelyContinuous (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ → ℝ) (h : S → circleDiffeoGroup),
    (∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t)) →
    (∀ (s : S) (t : ℝ), (h s).val (circleTurnPoint t) = circleTurnPoint (F s t)) →
    ∀ ξ η : H, Continuous fun s : S ↦ ‖inner ℂ η ((U (h s) : H →L[ℂ] H) ξ)‖

/-- The identity operators implement every group of homeomorphisms on the trivial net.
`db: circle-net-local-implementers` -/
theorem trivialCircleNet_localImplementers (G : Subgroup (OnePoint ℝ ≃ₜ OnePoint ℝ)) :
    LocalImplementers trivialCircleNet G (fun _ ↦ 1) where
  covariant g I := by
    change _ '' (trivialMobiusNet.algebras I : Set (ℂ →L[ℂ] ℂ)) =
      (trivialMobiusNet.algebras (I.map g.val) : Set (ℂ →L[ℂ] ℂ))
    simp [trivialMobiusNet_algebras]
  local_mem _ _ _ := one_mem _
  projective_mul _ _ := ⟨1, norm_one, by simp⟩

/-- The identity implementers of the trivial net are projectively continuous.
`db: circle-net-projective-continuity` -/
theorem trivialCircleNet_isProjectivelyContinuous :
    IsProjectivelyContinuous (H := ℂ) (fun _ ↦ 1) :=
  fun _ _ _ _ _ _ _ _ ↦ continuous_const

/-! ### An exclusion -/

private theorem LocalImplementers.exists_eq_smul_one {A : CircleNet H}
    {G : Subgroup (OnePoint ℝ ≃ₜ OnePoint ℝ)} {U : G → unitary (H →L[ℂ] H)}
    (h : LocalImplementers A G U) : ∃ z : ℂ, (U 1 : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) := by
  obtain ⟨z, _, he⟩ := h.projective_mul 1 1
  have hv : (U 1 : H →L[ℂ] H) * star (U 1 : H →L[ℂ] H) = 1 :=
    Unitary.mul_star_self_of_mem (U 1).property
  rw [mul_one] at he
  refine ⟨z, ?_⟩
  calc (U 1 : H →L[ℂ] H) = (U 1 : H →L[ℂ] H) * U 1 * star (U 1 : H →L[ℂ] H) := by
        rw [mul_assoc, hv, mul_one]
    _ = z • 1 := by rw [he, smul_mul_assoc, hv]

/-- A constant choice of a unitary with the two eigenvalues `1` and `-1` implements no group. -/
example (A : CircleNet H) (G : Subgroup (OnePoint ℝ ≃ₜ OnePoint ℝ)) (u : unitary (H →L[ℂ] H))
    {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) (hux : (u : H →L[ℂ] H) x = x)
    (huy : (u : H →L[ℂ] H) y = -y) : ¬ LocalImplementers A G (fun _ ↦ u) := by
  intro h
  obtain ⟨z, hz⟩ := h.exists_eq_smul_one
  have h₁ : (1 : ℂ) • x = z • x := by simpa [hux] using congrArg (fun T : H →L[ℂ] H ↦ T x) hz
  have h₂ : (-1 : ℂ) • y = z • y := by simpa [huy] using congrArg (fun T : H →L[ℂ] H ↦ T y) hz
  have := (smul_left_injective ℂ hy h₂).trans (smul_left_injective ℂ hx h₁).symm
  norm_num at this

end CftAnyons
