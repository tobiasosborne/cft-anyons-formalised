/- Statement of the comparison with L94: with one trial, unit objects and phase one, the ring Hamiltonian with
charged letters is the clock Hamiltonian. Statement only, it type-checks; no proof is written. -/
import CftAnyons.Defs.SectorHamiltonian
import CftAnyons.Defs.RingClock

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart ContinuousLinearMap
open scoped CategoryTheory.DaggerCategory InnerProductSpace
universe v u
namespace CategoryTheory.Center

theorem exists_trialObjects_sectorHamiltonian_eq (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ∃ T : TrialObjects C Unit, T.mark () = 𝟙_ C ∧ T.swept () = 𝟙_ C ∧ T.probe () = 𝟙_ C ∧
      ∃ hT : ∀ (N : ℕ) (a : ClockLetter Unit N), T.obj a = 𝟙_ C,
      ∀ {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (z : Center C) (a' X X' : C)
        [ExactPairing z.1 a'] [ExactPairing X X'] (b : Letter n R V → (𝟙_ C ⟶ X)) (h : 2 ≤ n * R)
        (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
          EuclideanSpace ℂ (Fin (n * R) → Option V)),
        sectorHamiltonian z a' X X' (fun l ↦ eqToHom (hT (n * R) l.1) ≫ b ⟨l.1.forget, l.2⟩) h
          (fun _ ↦ 1) (fun _ ↦ K) = clockHamiltonian z a' X X' b h K := by
  sorry
end CategoryTheory.Center
