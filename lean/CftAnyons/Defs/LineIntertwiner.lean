/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalisedEndomorphism

/-!
# Intertwiners on the line and Haag duality on the line

An intertwiner of two maps on the line is an operator that intertwines them on the algebras of all
bounded arcs. Haag duality on the line puts every operator that commutes with the bounded arcs
disjoint from a bounded arc `J` into the algebra of `J`.
-/

@[expose] public section

open Set

namespace CftAnyons
namespace CircleNet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `T` is an intertwiner from `ρ` to `σ` on the line: `T ρ(a) = σ(a) T` for every `a` in the
algebra of a bounded arc. `db: line-intertwiner` -/
def IsIntertwiner (A : CircleNet H) (ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, T * ρ a = σ a * T

/-- Haag duality on the line: an operator that commutes with the algebras of the bounded arcs
disjoint from the bounded arc `J` lies in the algebra of `J`. `db: circle-net-line-duality` -/
class HasLineDuality (A : CircleNet H) : Prop where
  /-- An operator that commutes with the bounded arcs disjoint from `J` lies in the algebra of `J`.
  `db: circle-net-line-duality` -/
  mem_of_commute : ∀ J : ProperArc, J.IsBounded → ∀ c : H →L[ℂ] H,
    (∀ M : ProperArc, M.IsBounded → Disjoint (M : Set (OnePoint ℝ)) J →
      ∀ b ∈ A.algebras M, Commute b c) → c ∈ A.algebras J

variable {A : CircleNet H} {ρ σ τ : (H →L[ℂ] H) → (H →L[ℂ] H)} {S T : H →L[ℂ] H}

/-- The identity operator intertwines a map with itself. `db: line-intertwiner` -/
theorem isIntertwiner_one (A : CircleNet H) (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) :
    A.IsIntertwiner ρ ρ 1 :=
  fun _ _ _ _ ↦ by rw [one_mul, mul_one]

/-- The product of two intertwiners is an intertwiner. `db: line-intertwiner` -/
theorem IsIntertwiner.mul (hS : A.IsIntertwiner σ τ S) (hT : A.IsIntertwiner ρ σ T) :
    A.IsIntertwiner ρ τ (S * T) :=
  fun J hJ a ha ↦ by rw [mul_assoc, hT J hJ a ha, ← mul_assoc, hS J hJ a ha, mul_assoc]

/-- The adjoint of an intertwiner of representations of the line restriction is an intertwiner in
the other direction. `db: line-intertwiner` -/
theorem IsIntertwiner.star (hT : A.IsIntertwiner ρ σ T)
    (hρ : A.IsLocallyNormalRep {J | J.IsBounded} ρ)
    (hσ : A.IsLocallyNormalRep {J | J.IsBounded} σ) : A.IsIntertwiner σ ρ (star T) := by
  intro J hJ a ha
  have h := congrArg Star.star (hT J hJ _ (star_mem ha))
  rw [hρ.map_star J hJ a ha, hσ.map_star J hJ a ha, star_mul, star_mul, star_star, star_star] at h
  exact h.symm

/-- Every operator on `ℂ` intertwines the identity with itself on the trivial net. -/
example (T : ℂ →L[ℂ] ℂ) : trivialCircleNet.IsIntertwiner id id T := by
  intro J _ a _
  have h (S : ℂ →L[ℂ] ℂ) : S = S 1 • 1 := by ext; simp
  rw [id_eq, h T, h a, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]

/-- The trivial net has Haag duality on the line. -/
example : trivialCircleNet.HasLineDuality where
  mem_of_commute J _ c _ := by
    rw [← SetLike.mem_coe]
    exact (trivialMobiusNet_algebras J).symm ▸ mem_univ c

end CircleNet
end CftAnyons
