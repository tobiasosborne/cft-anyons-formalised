/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RationalVacuumNet
import CftAnyons.Results.Fusion.UniformInverse
import CftAnyons.Results.Nets.UltralocalExample

/-!
# A lattice realised net with non-commutative arc algebras

The uniform inverse theorem applied to the ultralocal net. The net is not a conformal field theory.
The result shows that the theorem has an instance on an infinite-dimensional space, and nothing on
conformal field theories.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

/-- There is one rational vacuum net, on a space that is not finite-dimensional and with
non-commutative arc algebras, that is lattice realised on every unit site of every unitary fusion
category. It is `uniformInverse` applied to the net of `exists_isRationalVacuumNet_code`.

The net is the ultralocal net. It is not a conformal field theory. Its heat is an arbitrary one that
commutes with the rotations, it has nothing to do with a Hamiltonian, and the lattice Hamiltonians
are computed from it. So this is no evidence for a lattice realisation of a conformal field theory.
`module: ultralocal-lattice-realised.main` -/
theorem exists_isLatticeRealised_not_commute :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
      ¬ FiniteDimensional ℂ H ∧ IsRationalVacuumNet A R X ∧
        (∀ I, ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b) ∧
        ∀ {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
          [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C),
          ∃ (D' : (Center.isUnitary C).FullSubcategory)
            (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard C _ _ _ _ _ P),
            IsCentralPairing u.unitaryObj D' ∧
              IsLatticeRealised u.unitaryObj.obj.1 D'.obj.1 A R X := by
  obtain ⟨H, i₁, i₂, i₃, A, R, X, hfin, hA, -, hcomm⟩ := exists_isRationalVacuumNet_code
  refine ⟨H, i₁, i₂, i₃, A, R, X, hfin, hA, hcomm, fun u ↦ ?_⟩
  obtain ⟨D', P, hP, hD, h⟩ := uniformInverse u
  exact ⟨D', P, hP, hD, h hA⟩

end CategoryTheory.Center
