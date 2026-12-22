/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingSector
import CftAnyons.Results.Nets.VacuumMoveDefect

/-! # Moving the cuts of a sector by a small amount costs little in norm

The norm of an intertwiner from an irreducible representation of a net is the norm of its value at
any unit vector. So a small move of the cuts costs little in norm for the moving sector of an
irreducible locally normal representation, as it does for the moving vacuum. The bound on the move
depends on the representation. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

/-- An intertwiner from a family with scalar commutant, compatible with adjoints, has the norm of
its value at any unit vector. `module: sector-move-defect.norm` -/
theorem CircleNet.IsNetIntertwiner.norm_eq {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K']
    {ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {π : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')}
    (hirr : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (ρ I a)) → ∃ c : ℂ, T = c • 1)
    (hρ : ∀ I, ∀ a ∈ A.algebras I, star (ρ I a) = ρ I (star a))
    (hπ : ∀ I, ∀ a ∈ A.algebras I, star (π I a) = π I (star a))
    {S : K →L[ℂ] K'} (hS : A.IsNetIntertwiner ρ π S) {η : K} (hη : ‖η‖ = 1) : ‖S‖ = ‖S η‖ :=
  have : Nontrivial K := ⟨η, 0, norm_ne_zero_iff.1 (by simp [hη])⟩
  S.homothety_norm (hS.norm_apply_eq hirr hρ hπ hη)

/-- Moving stage `k` of an irreducible sector from the cuts `x` to `x'` agrees up to `δ` in norm
with stage `k` built at `x'`, with their amplitudes, if the cuts move by at most some `h` that
depends only on `k`, `δ`, the data and the representation. `module: sector-move-defect.defect` -/
theorem MovingSectorData.exists_move_defect_le {D : MovingVacuumData A R}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (E : MovingSectorData D π) (k : ℕ)
    (hA : A.IsStronglyAdditive) (hπ : A.IsLocallyNormalFamily univ π)
    (hirr : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h > 0, ∀ x x' : Fin (cutCount D.m k) → UnitAddCircle, (∀ i, ‖x' i - x i‖ ≤ h) → ∀ η,
      ‖(cutLaw D.ξ (cutJitter D.q) k x : ℂ) •
          (moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val
            (E.movingSector k x η) -
        (cutLaw D.ξ (cutJitter D.q) k x' : ℂ) •
          (moveGates (fun i ↦ D.W k (x' i)) fun i ↦ D.W (k + 1) (x' i)).val
            (E.movingSector k x' η)‖ ≤ δ * ‖η‖ :=
  E.exists_move_defect_le_of_star k hA
    (fun I a ha ↦ ((hπ.rep I (mem_univ I)).map_star I rfl a ha).symm) hirr hδ

end CftAnyons
